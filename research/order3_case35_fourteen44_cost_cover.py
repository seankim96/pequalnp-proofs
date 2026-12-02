"""Build a signed two-read cover with the replayed mass inequality for every block."""
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import gzip
import json

from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_signed_witness_table import BASE, POS, ROOT, numeral, supplies
from order3_case35_h19_and_or_and import check_record

NAME = 'PlaneCase35Fourteen44CostCover'
STEM = 'case35-h19-14-44-mask0'
DIGEST = '65a4e60472ce243635ecccdcc6ba6d74934e6a32948f16a58cce7bfe1754c7b7'


def profile(record):
    a, b, cert, extra, floor = record
    a, b, checked, k, width, weight, _ = check_record(
        (int(a, 16), int(b, 16), cert, extra), with_profile=True)
    if checked != floor:
        raise ValueError('advertised cost changed')
    return a, b, k, width + weight, floor


def main():
    results = ROOT / 'results'
    independent, dependent = frontier(results / (STEM + '-postmask-frontier-136.json.gz'), DIGEST)
    products = independent | dependent
    entries = []
    for mode in ('grouped', 'weighted'):
        with gzip.open(results / (STEM + '-' + mode + '-137.jsonl.gz'), 'rt') as stream:
            entries.extend(map(json.loads, stream))
    with ProcessPoolExecutor(max_workers=4) as pool:
        profiles = list(pool.map(profile, entries, chunksize=2))
    guard, anchor = BASE[32], BASE[3] & BASE[15]
    blocks = defaultdict(list)
    for target in sorted(products):
        eligible = [r for r in profiles if all(supplies(r[0], t, guard) or supplies(r[1], t, guard)
                                               for t in (anchor, target))]
        if eligible:
            blocks[max(eligible, key=lambda r: (r[4], r[3] - 20*r[2]))].append(target)
    covered = {p for ps in blocks.values() for p in ps}
    print('all / directly covered / outside new ledger', len(products), len(covered), len(products-covered))
    if covered != products:
        raise ValueError('the ledger does not cover the full inherited frontier')
    print('verified records / selected records', len(profiles), len(blocks))
    print('products by certified floor', sorted(Counter(r[4] for r,ps in blocks.items() for _ in ps).items()))
    rows = [f'({numeral(a)}, {numeral(b)}, {k}, {mass}, {floor}, [' +
            ',\n    '.join(map(numeral, ps)) + '])' for (a,b,k,mass,floor),ps in blocks.items()]
    definitions = [
        ('pack','List Nat → Nat','fun ds => ds.foldl (fun n d => n * 4503599627370496 + d) 0'),
        ('guard','Nat',numeral(guard)), ('anchor','Nat',numeral(anchor)),
        ('blocks','List (Nat × Nat × Nat × Nat × Nat × List Nat)','[\n  '+',\n  '.join(rows)+']'),
        ('dom','Nat → Nat → Bool',f'fun x y => ((x &&& y &&& {POS}) == (y &&& {POS})) && (((x &&& y) >>> 52) == (x >>> 52))'),
        ('reads','Nat → Nat → List Nat','fun a b => [a, a &&& guard, b, b &&& guard]')]
    package = """∀ row ∈ blocks,
    let k := row.2.2.1
    let mass := row.2.2.2.1
    let floor := row.2.2.2.2.1
    let products := row.2.2.2.2.2
    20 ≤ floor ∧ k * floor < mass ∧ mass ≤ k * (floor + 1) ∧
      ∃ x ∈ reads row.1 row.2.1, dom x anchor = true ∧
        ∀ p ∈ products, ∃ y ∈ reads row.1 row.2.1, dom y p = true"""
    prop = package + """ ∧
          ∀ g : Nat, mass ≤ k * (g + 1) → floor ≤ g"""
    proof = """  intro row hr
  obtain ⟨f, lo, hi, x, hx, ax, each⟩ := table row hr
  refine ⟨f, lo, hi, x, hx, ax, ?_⟩
  intro p hp
  obtain ⟨y, hy, dy⟩ := each p hp
  refine ⟨y, hy, dy, ?_⟩
  intro g budget
  apply Classical.byContradiction
  intro small
  have le : g + 1 ≤ row.2.2.2.2.1 := by omega
  exact (Nat.not_lt_of_ge (Nat.le_trans budget (Nat.mul_le_mul_left _ le))) lo"""
    header = 'set_option maxRecDepth 30000 in\nset_option maxHeartbeats 64000000 in\n'
    source = 'import Init\n\nnamespace PEqualNP.Research\n\n'
    source += 'set_option maxRecDepth 30000\nset_option maxHeartbeats 64000000\n\n'
    source += ''.join(f'private def {n} : {t} := {v}\n\n' for n,t,v in definitions)
    source += header + 'private theorem table :\n    '+package+' := by decide\n\n'
    source += header + f'theorem {NAME} :\n    {prop} := by\n{proof}\n\nend PEqualNP.Research\n'
    statement = ''.join(f'let {n} : {t} := {v}\n' for n,t,v in definitions) + prop + '\n'
    (ROOT.parent/'lean/PEqualNP/Research'/(NAME+'.lean')).write_text(source)
    (ROOT/'statements'/(NAME+'.txt')).write_text(statement)


if __name__ == '__main__':
    main()
