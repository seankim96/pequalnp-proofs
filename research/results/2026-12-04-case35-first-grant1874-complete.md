# L-meta-2625 · case 35 · first OR 1874

The public [unit record](https://data.pequalnp.com/data/lemma/L-meta-2625.20e5c8a55a15.json) was still a conjecture in the 08:28 KST project snapshot on 4 December 2026. Work resumed at fork commit `6b96482dfd3ceae30f9b36171145e5e4674927e1`. The last confirmed desk disposition was set aside. This session did not hold a desk lease. PRs #7762 and #8170 had merged with accepted checks and no actionable review requests. The initial fork inventory had 233 heads and the account had no open upstream PRs.

## Exclusion of this first OR

The 17-gate prefix supplies 43 wires. The 46-gate suffix has 17 guard-reading ANDs, 10 ordinary ANDs and 19 ORs with 19 guard reads in total. The relaxation grants free conjunctions and permits wire sharing. First representative 1874 equals the OR of prefix wires 6 and 10 on all 52 positive and 468 negative tests. Charging it leaves 18 ORs and extends the bank to 44 wires. The maximum singleton clean-cover minimum is 19, attained on rows 46, 377 and 379 (zero-based negative indices). In particular, finishing with a single conjunction is impossible.

Charging a second OR leaves 17 ORs. Exact cover excluded 2,966 of the 2,967 maximal second choices. Their simultaneous pivot minima ranged from 22 to 44 terms, above the 18-term allowance. All 2,966 have packing certificates. There are 16 single-pivot, 2,878 two-pivot, 51 three-pivot and 21 four-pivot certificates. Rechecking reusable witnesses reduces the number of distinct certificates to 33. The remaining second choice, 456, equals known excluded first choice 1584 on all 520 tests. Since the original first OR reads only prefix wires, it can be evaluated after this donor, preserving the two granted output words. The complete branch verdict is **numerically excluded**. The ledger now leaves 155 first representatives, starting at **1878**.

## Common-signature cover lemma

`PlaneSignatureCoverCapacity` works for arbitrary input columns and any native fan-in-two monotone circuit satisfying the labeled tests. The construction records one Boolean per OR on every input. For any set of negative rows with the same signature as a pivot, there is a disjunction of at most `1 + f` conjunctions over the original columns (with constant false available), where `f` counts the false signature bits. This disjunction accepts every positive and rejects the entire selected set together. No condition is imposed on other negatives. The proof pulls a conjunction back through the OR gates. At a common false gate both branches are false on the selected rows, so splitting costs at most one additional term. The Lean statement quantifies the resulting signature existentially.

For the 44-wire bank above, suppose a continuation handles all 520 tests with 18 ORs. The three rows of singleton cost 19 must have the all-false signature. Their joint minimum remains exactly 19. For each of the 468 rows we recomputed the least cover rejecting it together with the three mandatory rows. Only five further rows can individually join the all-false class. All 32 subsets of these five were checked by exact dynamic programming. Eleven subsets are feasible, including the empty subset. Every feasible addition lies in one of these two maximal sets:

| Mandatory negative rows | Maximal additional rows | Total |
|---|---|---:|
| 46, 377, 379 | 44, 47, 378 | 6 |
| 46, 377, 379 | 349, 374 | 5 |

Thus the all-false signature can occur on at most six negatives. At least 462 negatives would have a true signature bit, so some one of the 18 bits would be true on at least 26 negatives. These are necessary conditions. The six-row maximum is attainable by a 19-term conjunction cover of this projection. The independent second-choice enumeration excludes a continuation meeting *all* the tests under first choice 1874. The unrestricted 63-gate verdict remains **open**.

## Reproduction and budgets

Run from the fork root:

```bash
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1874-complete-183.json.gz --recompute --raw-replay
python research/order3_case35_grant1874_signature.py
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSignatureCoverCapacity.lean research/statements/PlaneSignatureCoverCapacity.txt check
```

Exact residual DP used four workers in batches of twelve and no timeout. Packing search allowed 20,000 nodes per query. The signature minima and subset DP used no deadline. No branch required a depth-four projected traversal or raw solver replay; those timed searches were never invoked. No query returned UNKNOWN. The checker used Lean 4.36.0 and the definitions from upstream commit `e1dd5bee2d91f54463727310b34ede06869b86dd`. Its target was the general signature-cover lemma. The ledger and the numerical class bound are replayed by Python.

The checker returned **ACCEPTED (check)**, rechecking 2,179 constants with axioms propext, Quot.sound and Classical.choice. All 94 definition file hashes matched upstream. Both numerical audits completed and all three regression tests passed. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/e1dd5bee2d91f54463727310b34ede06869b86dd...seankim96:research/l-meta-2625-signature-cover-capacity) is available on the fork. The lemma proves a necessary condition and does not have the conclusion required for an upstream desk submission.
