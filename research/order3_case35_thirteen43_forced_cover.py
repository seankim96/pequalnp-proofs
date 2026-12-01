"""Emit a Lean lower and upper bound for covers by the recorded OR(13,43) pools."""
from pathlib import Path
import gzip
import json

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_masked_certificate_cover import minimum_cover
from order3_case35_signed_witness_table import BASE, numeral, supplies

ROOT = Path(__file__).resolve().parent
STEM = 'case35-h19-13-43-mask0-'
NAME = 'PlaneCase35Thirteen43ForcedCover'
DIGEST = '3071fa568f3593a925121c7d20425f27b7c6305cdc7571eb378dbf3d0e8a2bd7'

def lean_list(items):
    return '[\n  ' + ',\n  '.join(items) + ']'


def main():
    results = ROOT / 'results'
    left, right = frontier(results / (STEM + 'postmask-frontier-128.json.gz'), DIGEST)
    targets = sorted(left | right)
    pools = []
    for mode in ('grouped', 'weighted'):
        with gzip.open(results / (STEM + mode + '-129.jsonl.gz')) as data:
            for row in data:
                a, b, floor = verify(json.loads(row))
                if floor >= 20 and (a, b) not in pools:
                    pools.append((a, b))
    anchor, guard = BASE[3] & BASE[15], BASE[32]
    def hit(pool, t):
        return any(supplies(w, t, guard) for w in pool)
    clauses = [frozenset(i for i, pair in enumerate(pools) if hit(pair, anchor) and hit(pair, t))
               for t in targets]
    selected = minimum_cover(clauses)
    # A private product forces its one catalog record into every covering list.
    private = {next(iter(c)): t for c, t in zip(clauses, targets) if len(c) == 1}
    if set(selected) != set(private):
        raise ValueError('the minimum cover is not certified by private products')
    print('targets, catalog size, forced lower bound, cover upper bound',
          len(targets), len(pools), len(private), len(selected))
    def pair_text(i):
        a, b = pools[i]
        return f'({numeral(a)}, {numeral(b)})'
    defs = [
        ('pack', 'List Nat → Nat', 'fun ds => ds.foldl (fun n d => n * 4503599627370496 + d) 0'),
        ('guard', 'Nat', numeral(guard)), ('anchor', 'Nat', numeral(anchor)),
        ('dom', 'Nat → Nat → Bool',
         'fun x y => ((x &&& y &&& 4503599627370495) == (y &&& 4503599627370495)) && (((x &&& y) >>> 52) == (x >>> 52))'),
        ('supplies', '(Nat × Nat) → Nat → Bool',
         'fun r p => dom r.1 p || dom (r.1 &&& guard) p || dom r.2 p || dom (r.2 &&& guard) p'),
        ('accepts', '(Nat × Nat) → Nat → Bool', 'fun r p => supplies r anchor && supplies r p'),
        ('catalog', 'List (Nat × Nat)', lean_list(map(pair_text, range(len(pools))))),
        ('marked', 'List ((Nat × Nat) × Nat)',
         lean_list(f'({pair_text(i)}, {numeral(private[i])})' for i in selected)),
        ('chosen', 'List (Nat × Nat)', 'marked.map Prod.fst'),
        ('targets', 'List Nat', lean_list(map(numeral, targets)))]
    prop = f'''chosen.length = {len(selected)} ∧ (∀ r ∈ chosen, r ∈ catalog) ∧
    (∀ p ∈ targets, ∃ r ∈ chosen, accepts r p = true) ∧
    ∀ menu : List (Nat × Nat), (∀ r ∈ menu, r ∈ catalog) →
      (∀ p ∈ targets, ∃ r ∈ menu, accepts r p = true) →
      (∀ r ∈ chosen, r ∈ menu) ∧ {len(selected)} ≤ menu.length'''
    proof = f'''  refine ⟨by decide, by decide, by decide, ?_⟩
  intro menu inside cover
  have privateHits : ∀ e ∈ marked, e.2 ∈ targets ∧
      ∀ r ∈ catalog, accepts r e.2 = true → r = e.1 := by decide
  have forced : ∀ r ∈ chosen, r ∈ menu := by
    intro r hr
    obtain ⟨e, he, eq⟩ := List.mem_map.mp hr
    obtain ⟨s, hs, hit⟩ := cover e.2 (privateHits e he).1
    have same := (privateHits e he).2 s (inside s hs) hit
    simpa only [same, eq] using hs
  have distinct : chosen.Nodup := by decide
  have n : chosen.length = {len(selected)} := by decide
  exact ⟨forced, n ▸ distinct.length_le_of_subset forced⟩'''
    source = 'import Init\n\nnamespace PEqualNP.Research\n\n'
    source += ''.join(f'private def {n} : {t} := {v}\n\n' for n,t,v in defs)
    source += f'set_option maxRecDepth 8000 in\nset_option maxHeartbeats 8000000 in\ntheorem {NAME} :\n  {prop} := by\n{proof}\n\nend PEqualNP.Research\n'
    stmt = ''.join(f'let {n} : {t} := {v}\n' for n,t,v in defs) + prop + '\n'
    (ROOT.parent / 'lean/PEqualNP/Research' / (NAME + '.lean')).write_text(source)
    (ROOT / 'statements' / (NAME + '.txt')).write_text(stmt)


if __name__ == '__main__':
    main()
