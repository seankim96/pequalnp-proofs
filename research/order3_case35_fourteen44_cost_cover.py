"""Build a signed two-read cover with the replayed mass inequality for every block."""
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import argparse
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


def main(masked=False, fifteen42=False, fifteen43=False, fifteen44=False):
    stem = STEM if not masked else 'case35-h19-14-44-mask1'
    digest = DIGEST if not masked else '50587b21653b39431aadd5ab14264b5b841dcb033f329f2ac4887a436d750335'
    session = 138 if masked else 137
    name = 'PlaneCase35Fourteen44MaskedMargin' if masked else NAME
    if fifteen42 and masked:
        stem = 'case35-h19-15-42-mask1'
        digest = '9eef0149beb9cfc78991e678bcfb8e9d148154ab13f880038e82d7d224a41df3'
        session = 142
        name = 'PlaneCase35Fifteen42MaskedBudget'
    elif fifteen42:
        stem = 'case35-h19-15-42-mask0'
        digest = 'b368f689639b6bd7d67eb043bb175d5c00f5364e957ba3ce615552b5efe0d560'
        session = 141
        name = 'PlaneCase35Fifteen42CostDistribution'
    if fifteen43:
        stem = 'case35-h19-15-43-mask1'
        digest = 'cb4befd81d0c77413fc77bd5df3f4a79d0f75768d984c1871c4e87332782144c'
        session = 143
        name = 'PlaneCase35Fifteen43MaskedBudget'
    if fifteen44:
        stem = 'case35-h19-15-44-mask0'
        digest = 'd25e36ef58718de1add14cafb97765d291678d36a58e6f8fec8112fe7a03e761'
        session = 144
        name = 'PlaneCase35Fifteen44CostBudget'
    if fifteen44 and masked:
        stem = 'case35-h19-15-44-mask1'
        digest = '20063dfabdb85a12716365fa916b6c175067fefbae450cb2f781a87250edd728'
        session = 146
        name = 'PlaneCase35Fifteen44MaskedLoss'
    results = ROOT / 'results'
    independent, dependent = frontier(results / (stem + f'-postmask-frontier-{session-1}.json.gz'), digest)
    products = independent | dependent
    entries = []
    for mode in ('grouped', 'weighted'):
        with gzip.open(results / (stem + f'-{mode}-{session}.jsonl.gz'), 'rt') as stream:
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
    residual = sorted(products - covered)
    if fifteen44 and not masked:
        if len(residual) != 2 or not set(residual) <= independent - dependent:
            raise ValueError("unexpected independent residual frontier")
    elif covered != products:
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
    if fifteen44:
        definitions.append(('residual', 'List Nat', '[' + ', '.join(map(numeral, residual)) + ']'))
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
    if masked or fifteen43:
        margin = min(mass - 20*k for _, _, k, mass, _ in blocks)
        tight = sum(len(ps) for (_, _, k, mass, _), ps in blocks.items() if mass - 20*k == margin)
        print('minimum mass surplus over 19 ORs / attaining products', margin, tight)
        prop = '(' + prop + f""") ∧
    (∀ row ∈ blocks, ∀ loss : Nat, loss < {margin} →
      20 * row.2.2.1 < row.2.2.2.1 - loss) ∧
    (∃ row ∈ blocks, row.2.2.2.2.2 ≠ [] ∧ row.2.2.2.1 - {margin} = 20 * row.2.2.1)"""
        cover_proof = '\n'.join('  ' + line for line in proof.splitlines())
        proof = f"""  constructor
  ·
{cover_proof}
  · have lower : ∀ row ∈ blocks, 20 * row.2.2.1 + {margin} ≤ row.2.2.2.1 := by decide
    constructor
    · intro row mem loss small
      have bound := lower row mem
      omega
    · decide"""
    if fifteen42 or fifteen43 or fifteen44:
        # A count of targets, not a count of certificate records.
        over20 = sum(len(ps) for r, ps in blocks.items() if r[4] > 20)
        counts = (
            f"(blocks.map (fun row => row.2.2.2.2.2.length)).sum = {len(covered)} ∧\n"
            f"    (blocks.map (fun row => if 20 < row.2.2.2.2.1 then row.2.2.2.2.2.length else 0)).sum = {over20}"
        )
        if (masked and not fifteen44) or fifteen43:
            counts += ' ∧ (blocks.flatMap (fun row => row.2.2.2.2.2)).Nodup'
        prop = '(' + prop + ') ∧ ' + counts
        proof = '  constructor\n  ·\n' + '\n'.join('  ' + line for line in proof.splitlines()) + '\n  · decide'
    if fifteen43 or fifteen44:
        # Characterize exactly which budgets pass each integer mass test.
        prop = '(' + prop + """) ∧
    ∀ row ∈ blocks, ∀ g : Nat,
      row.2.2.2.1 ≤ row.2.2.1 * (g+1) ↔ row.2.2.2.2.1 ≤ g"""
        body = '\n'.join('  ' + line for line in proof.splitlines())
        proof = f"""  constructor
  ·
{body}
  · intro row hr g
    obtain ⟨_, lo, hi, _⟩ := table row hr
    constructor
    · intro bound
      apply Classical.byContradiction
      intro small
      have le : g+1 ≤ row.2.2.2.2.1 := by omega
      exact (Nat.not_lt_of_ge (Nat.le_trans bound (Nat.mul_le_mul_left _ le))) lo
    · intro enough
      exact Nat.le_trans hi (Nat.mul_le_mul_left _ (Nat.succ_le_succ enough))"""
    if fifteen44:
        prop = '(' + prop + f""") ∧ residual.length = {len(residual)} ∧ residual.Nodup ∧
    ∀ row ∈ blocks, ∀ p ∈ row.2.2.2.2.2, p ∉ residual"""
        body = '\n'.join('  ' + line for line in proof.splitlines())
        proof = '  constructor\n  ·\n' + body + '\n  · decide'
    if fifteen44 and masked:
        prop = '(' + prop + """) ∧
    ∀ row ∈ blocks, ∀ drop loss : Nat, drop ≤ row.2.2.1 →
      (row.2.2.2.1 - loss ≤ 20 * (row.2.2.1 - drop) ↔
       row.2.2.2.1 - 20 * row.2.2.1 + 20 * drop ≤ loss)"""
        body = '\n'.join('  ' + line for line in proof.splitlines())
        proof = f"""  constructor
  ·
{body}
  · intro row hr drop loss hd
    obtain ⟨hf, lo, _, _⟩ := table row hr
    have h := Nat.mul_le_mul_left row.2.2.1 hf
    rw [Nat.mul_comm row.2.2.1 20] at h
    rw [Nat.mul_sub]
    omega"""
    header = 'set_option maxRecDepth 30000 in\nset_option maxHeartbeats 64000000 in\n'
    source = 'import Init\n\nnamespace PEqualNP.Research\n\n'
    source += 'set_option maxRecDepth 30000\nset_option maxHeartbeats 64000000\n\n'
    source += ''.join(f'private def {n} : {t} := {v}\n\n' for n,t,v in definitions)
    source += header + 'private theorem table :\n    '+package+' := by decide\n\n'
    source += header + f'theorem {name} :\n    {prop} := by\n{proof}\n\nend PEqualNP.Research\n'
    statement = ''.join(f'let {n} : {t} := {v}\n' for n,t,v in definitions) + prop + '\n'
    (ROOT.parent/'lean/PEqualNP/Research'/(name+'.lean')).write_text(source)
    (ROOT/'statements'/(name+'.txt')).write_text(statement)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    pair = parser.add_mutually_exclusive_group()
    pair.add_argument('--fifteen42', action='store_true')
    pair.add_argument('--fifteen43', action='store_true', help='left-guarded OR(15,43)')
    pair.add_argument('--fifteen44', action='store_true', help='unmasked OR(15,44) partial cover')
    parser.add_argument('--masked', action='store_true')
    args = parser.parse_args()
    main(args.masked, args.fifteen42, args.fifteen43, args.fifteen44)
