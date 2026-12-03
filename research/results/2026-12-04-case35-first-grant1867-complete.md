# Case 35, first OR 1867

The 4 December 2026 04:26 KST [project snapshot](https://data.pequalnp.com/data/lemma/L-meta-2625.20e5c8a55a15.json) lists L-meta-2625 as a conjecture. The last confirmed desk disposition was set aside. This session held no lease. The fork had 229 branch heads and seankim96 had no open upstream PRs. PRs #7762 and #8170 were merged with accepted checks and no actionable requests. Research parent commit: `6fa9252578b95ed81ffb5b64d3f20c62d0bf23fc`.

## First OR 1867 is excluded in the test relaxation

The 17-gate prefix supplies 43 wires. The 46 remaining gates comprise 17 guard-reading ANDs, 10 ordinary ANDs and 19 ORs under the 19-total-guard-reads constraint. We grant free conjunctions and arbitrary sharing on 52 positive and 468 negative tests. First OR 1867 combines prefix wires 21 and 22 and leaves 18 ORs. A single conjunction cannot finish the circuit. Forty negative rows each require 18 clean terms even when considered separately.

After paying for a second OR, at most 17 ORs remain. For 2,899 of the 2,900 maximal second choices, the simultaneous cover number on the selected tight rows is between 19 and 44. Each selected negative individually requires at least 18 terms. The joint-cover criterion then rules these choices out. Direct packing certificates exist for all 2,899 ranks, using two pivots for 2,800, three for 88 and four for 11. Twelve reusable certificates suffice across those banks. The remaining second choice, rank 455, equals excluded first rank 1584 on all 520 tests. Both operands of first choice 1867 are prefix wires, so its evaluation can be moved after the donor. No projected continuations required search. This removes one of the previous 160 first representatives. The next of the remaining 159 is 1869. The unrestricted 63-gate problem remains open.

Exact cover used four workers, batches of 12 and no deadline. The packing search for second choices allowed 20,000 nodes per query. No run timed out. The ledger includes the ordered-bank digest, predecessor hash, residual minima, witnesses, reusable certificate groups and remaining ranks.

## Exact cost against a single negative

On the 44 wires available after the first OR, we computed the exact additional OR cost of accepting all 52 positives while rejecting each negative separately. A cover by m pivot-false wires gives a native chain of m−1 ORs. A packing of m distinct positives gives the matching lower bound because a pivot-false conjunction can hit at most one of them. For each of the 468 rows, the ledger records a wire cover and a packing of the same size. A 100,000-node clique budget per row sufficed for all packings.

| Additional ORs | Number of negative rows |
|---:|---:|
| 11 | 12 |
| 12 | 29 |
| 13 | 72 |
| 14 | 91 |
| 15 | 114 |
| 16 | 110 |
| 17 | 40 |

The worst single negative needs 17 ORs while 18 are available. Each upper-bound circuit can depend on the negative. The separate Lean instance for negative 46 proves the 17-OR lower bound and evaluates an explicit matching circuit on its 53 rows. The audit compares its input masks, pivot, packing and gate operands to the ledger.

To test the one-slack coloring approach before the second OR, we computed exact simultaneous minima on all 780 pairs of the 40 hardest negatives, without a deadline. There are 560 pairs with minimum at least 20. The ledger contains a proper 11-coloring of that graph. Thus this particular pair test cannot rule out 19 colors. The coloring is only a result about the necessary condition.

## A single-negative OR normal form in Lean

For any nonempty list of positives, any one negative and any list of Boolean input columns, every separating fan-in-two monotone circuit has a separator using only binary OR gates. The replacement's *total* gate count is at most the original circuit's OR count. The proof pulls a clean cover back through the circuit, chooses a pivot-false literal per useful term, and compiles the selected wires into a well-indexed native OR chain. The result allows arbitrary sharing in the original circuit.

Pinned Lean 4.36.0 returned **ACCEPTED (check)** for the theorem against its stated type. The kernel rechecked 2,196 constants using propext, Classical.choice and Quot.sound. All 94 definition hashes matched upstream `ae95b7b92f703cdd850d0828a2f48ad2041fc8af`. The [single-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/ae95b7b92f703cdd850d0828a2f48ad2041fc8af...seankim96:research/l-meta-2625-single-pivot-or-normal-form) adds the checked theorem at `f659db4b881ad17e76bc777a3abb95c10e2246b9`. The fork also retains the concrete Lean example and numerical checkpoint. The project desk unit's full lower bound is still unresolved.

## Replay

Run from the research checkout, with the pinned toolchain and the research imports built for the concrete example.

```sh
p=research/results/case35-grant1867-complete-179.json.gz
python research/order3_case35_grant1599_completion.py --checkpoint "$p" --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSinglePivotOrNormalForm.lean research/statements/PlaneSinglePivotOrNormalForm.txt check
(cd lean && lake env lean ../research/PlaneGrant1867SinglePivotExact.lean)
```
