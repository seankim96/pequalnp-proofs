"""Replay the OR(13,44) cost certificates and prove their row-deletion margins."""
import gzip
import json
from collections import Counter
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_and_or_and import check_record
from order3_case35_signed_witness_table import BASE, supplies

ROOT = Path(__file__).resolve().parent
STEM = 'case35-h19-13-44-mask0-'
NAME = 'PlaneCase35Thirteen44RowLoss'
DIGEST = 'fa657d62f0f88d1df115e0e0a4b2d5f44e8fddadb818863e2b160897fb585e5e'

CORE = '''private theorem sumBound (xs : List Nat) (b : Nat) (h : ∀ x ∈ xs, x ≤ b) :
    xs.sum ≤ b * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem retained (k need extra budget : Nat)
    (strict : 20*k + extra*budget < need)
    (kept erased : List Nat) (hk : kept.length + erased.length = k)
    (hn : need ≤ kept.sum + erased.sum) (hd : erased.length ≤ budget)
    (hc : ∀ n ∈ erased, n ≤ 20 + extra) :
    ∃ n ∈ kept, 20 < n := by
  apply Classical.byContradiction
  intro missing
  have hkeep := sumBound kept 20 (fun n hn => Nat.le_of_not_gt (fun h => missing ⟨n, hn, h⟩))
  have hlost := sumBound erased (20 + extra) hc
  have hb := Nat.mul_le_mul_left extra hd
  rw [Nat.add_mul] at hlost
  rw [← hk, Nat.mul_add] at strict
  omega
'''


def main():
    results = ROOT / 'results'
    left, right = frontier(results / (STEM + 'postmask-frontier-129.json.gz'), DIGEST)
    by_product = {p: [] for p in left | right}
    profiles = set()
    guard, anchor = BASE[32], BASE[3] & BASE[15]
    for mode in ['grouped', 'weighted']:
        with gzip.open(results / (STEM + mode + '-130.jsonl.gz')) as ledger:
            for line in ledger:
                a, b, cert, extra, recorded = json.loads(line)
                row = int(a, 16), int(b, 16), cert, extra
                x, y, floor, k, width, trace, max_width = check_record(row, with_profile=True)
                if floor != recorded or not any(supplies(w, anchor, guard) for w in (x, y)):
                    raise ValueError('rank or anchor replay failed')
                # Two eight-bit traces each charge at most eight entries per row.
                excess = max(0, max_width + 16 - 20)
                margin = width + trace - 20*k
                assert margin > 0
                budget = min(k-1, (margin-1)//excess) if excess else k-1
                profiles.add((k, width+trace, excess, budget))
                for p, witnesses in by_product.items():
                    if any(supplies(w, p, guard) for w in (x, y)):
                        witnesses.append((floor, budget))
    print('frontier / covered / residual', len(by_product), sum(map(bool, by_product.values())),
          sum(not ws for ws in by_product.values()))
    for idx, label in enumerate(['OR cost floor', 'guaranteed lost rows']):
        print(label, sorted(Counter(max(w[idx] for w in ws) for ws in by_product.values() if ws).items()))
    print('distinct aggregate profiles', len(profiles))
    table = '[' + ',\n  '.join(str(r) for r in sorted(profiles)) + ']'
    typ = 'List (Nat × Nat × Nat × Nat)'
    prop = '''∀ row ∈ profiles, ∀ kept erased : List Nat,
    kept.length + erased.length = row.1 →
    row.2.1 ≤ kept.sum + erased.sum →
    erased.length ≤ row.2.2.2 →
    (∀ n ∈ erased, n ≤ 20 + row.2.2.1) → ∃ n ∈ kept, 20 < n'''
    proof = '''  have margins : ∀ r ∈ profiles, 20*r.1 + r.2.2.1*r.2.2.2 < r.2.1 := by decide
  intro row hr
  exact retained _ _ _ _ (margins row hr)'''
    source = 'import Init\n\nnamespace PEqualNP.Research\n\n' + CORE + '\n'
    source += f'private def profiles : {typ} := {table}\n\n'
    source += f'set_option maxRecDepth 8000 in\ntheorem {NAME} :\n  {prop} := by\n{proof}\n\nend PEqualNP.Research\n'
    (ROOT.parent / 'lean/PEqualNP/Research' / (NAME + '.lean')).write_text(source)
    (ROOT / 'statements' / (NAME + '.txt')).write_text(f'let profiles : {typ} := {table}\n{prop}\n')


if __name__ == '__main__':
    main()
