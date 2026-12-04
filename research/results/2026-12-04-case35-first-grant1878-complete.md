# L-meta-2625, case 35, first OR 1878

Continue from `2dfe9d440902bbe51ecc6329c83790b8ccec78a1`. The public project snapshot of 4 December 2026, 09:29 KST, lists the unrestricted 63-gate question as a conjecture. The desk row at 09:32 KST had three live reductions. The exact-unit request returned a null gap and “not open”. No lease was acquired. The fork had 234 prepared branch heads. No upstream PR from the account was open. Both #7762 and #8170 had merged with accepted checks.

## Exhaustive numerical exclusion

The prefix uses 17 gates and exposes 43 wires. The suffix budget is 46 gates, with 17 guard-reading ANDs, 10 ordinary ANDs, 19 ORs and exactly 19 guard reads. In the relaxation conjunctions are free and wires may be shared. The first OR is `w14 OR (w2 AND w15)` on all 52 positive and 468 negative rows (zero-based). The auditor evaluates each conjunction before combining its result with the other operand. Its truth word was reconstructed from the prefix, then matched against the hashed parent archive. The maximum individual clean-cover cost is 19, attained on rows 48, 377 and 379. Thus stopping after this grant using only conjunctions is impossible.

A second OR leaves 17 ORs. Under this budget the simultaneous cover on tight pivots can use at most 18 terms. Exact residual DP excludes 2,830 of the 2,831 maximal second choices, with costs from 26 to 44. Independently replayable packing witnesses cover every one of these choices. Reusing witnesses requires 25 different certificates. The remaining second choice 406 equals the already excluded first grant 1584 on all 520 rows. The original first OR can be evaluated after that grant using its original prefix operands. Exchanging the two grants therefore excludes this last choice.

**Numerical verdict:** first representative 1878 excluded in case 35. There are 154 remaining first representatives, starting with 1881. The unrestricted verdict is open.

## Exact OR optimum for a projection shared by 941 second choices

For each group assigned to a single packing witness, form a candidate column by taking the Boolean union on the positive rows and intersection on the negatives. A certificate checked against this column also works for any weaker grant, by monotonicity. Split a group when extending the column would invalidate its certificate. All 245 resulting groups were checked against their reconstructed columns. The largest group contains 941 second choices and uses source certificate 402 at negative row 48. The ledger records every rank, certificate and envelope.

The Lean theorem `PEqualNP.Research.PlaneGrant1878EnvelopeBound` considers arbitrary fan-in-two monotone circuits, with the 44 fixed inputs and one auxiliary Boolean input. On each positive, the auxiliary bit may be no larger than its envelope bit; on each selected negative, it may be no smaller. Classification under these independent per-row choices implies at least 18 OR gates. This rules out the available 17 ORs for the entire group once the Python reconstruction binds the rows and ranks to the Lean statement. The checker verifies the lower bound for the stated projection. The full branch exclusion and rank-to-envelope mapping are computational.

On these 52 positives and negative row 48, the bound is sharp. The explicit witness ORs together base wires 0, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24 and 25. Its 18 binary ORs ignore the auxiliary bit. The upper bound holds for both values of that bit on every row. The verifier checks existence and the universal lower bound together. The Python audit additionally evaluates the circuit on all 520 tests: it rejects only negative 48 and accepts the other 467 negatives. Thus the optimum of 18 applies to the projection, while this particular circuit fails the full specification.

## Replay

From the research fork root:

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1878-complete-184.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1878EnvelopeBound.lean research/statements/PlaneGrant1878EnvelopeBound.txt check
```

Exact residual search used four workers, batches of twelve, and no timeout. Packing search allowed 20,000 nodes per query. No projected or raw search jobs remained. No timeout occurred. Full numerical audit: 2,830 residual exclusions, one exchange, zero projected jobs. All three regression tests passed and the earlier first-1870 ledger passed the updated operand and envelope auditor.

Lean 4.36.0, repository checker: **ACCEPTED (check)**, 2,258 constants kernel re-checked. The manifest contained one research module and 94 definitions whose hashes matched upstream `19c65eebd5954de5094ccb79a3e8c47f3a43a520`. The checker reported the standard axioms propext, Quot.sound and Classical.choice. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/19c65eebd5954de5094ccb79a3e8c47f3a43a520...seankim96:research/l-meta-2625-grant1878-envelope-optimum) preserves the checked theorem. The projection has a different conclusion from the full desk unit, whose three official reduction slots were occupied.
