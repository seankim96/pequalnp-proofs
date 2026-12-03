# Case 35 residual pivot factors

L-meta-2625, resumed from 53a19d6f659ce7b577dd5b0fa37fb496d1505c74 with 351 unresolved first-OR representatives. The [December 3 project map](https://data.pequalnp.com/data/map/overview.2ee6b50699e0.json) lists the unrestricted problem as conjectural. The desk returned not_open / set_aside. This session held no lease. Both #7762 and #8170 were merged and had no inline review threads. There were no open PRs by seankim96. The fork had 215 branch heads at session start.

## Exact decomposition

Partition a bank into old wires and added wires. For any conjunction, split its factors between the two banks. A negative row where an added factor is false imposes no further condition. On every remaining negative row the conjunction of the old factors must be false. Conversely, any pair of conjunctions satisfying this residual condition gives a valid conjunction on the combined bank. The equivalence preserves the entire Boolean output column, admits empty factors and makes no assumption that the two banks are disjoint.

The replay enumerates subsets of the short added path, keeping their positive support and surviving pivot rows. For each residual pivot set it computes maximal positive supports of clean old-bank terms. Multiplying by the added support preserves dominance. Taking the union over the path products therefore preserves the exact minimum cover. The replay also memoizes single-row subproblems using the positive supports of all added wires false on that row. Its 768-entry and 512-entry cache limits bound the number of retained single-row and residual-pivot problems respectively. All caches are local to a grant. The primary search is unchanged.

All tests use 52 positives and 468 negatives in the actual case. Case 35 fixes 17 prefix gates, 43 available prefix wires, and 19 guard reads. Its 46-gate suffix has 17 guard-reading ANDs, 10 ordinary ANDs, and 19 ORs. The experiment supplies the first suffix OR and allows unlimited free conjunctions and reuse with at most 18 more ORs. An exclusion requires an empty primary frontier and identical level counts from the independent replay. A timeout in either pass is UNKNOWN. OPEN denotes an inconclusive nonempty frontier.

The regression in test_order3_case35_residual_pivots.py uses all 816 multisets of three wires on two positive and two negative rows. It compares exact minimum covers against direct enumeration for four choices of pivot set, four bank splits (including empty old or added banks), and all four positive masks. All 52,224 comparisons passed, as did both preceding pivot regression suites. The finite grant verdicts are numerical; the Lean theorem concerns the exact algebraic factorization.

## Reproduction

From the fork root use `python research/order3_case35_first_or_batch.py research/results/case35-joint-pivots-166.json.gz --joint` with each row of the table. The time budget applies separately to each primary search and replay per grant. Unfactored runs pass `--unfactored-replay`.

| Offset | Limit | Depth | Seconds per pass | Workers | Replay |
|---:|---:|---:|---:|---:|---|
| 0 | 2 | 6 | 720 | 2 | Unfactored |
| 2 | 72 | 5 | 16 | 4 | Unfactored |
| 74 | 130 | 5 | 12 | 4 | Residual factors |
| 204 | 147 | 5 | 15 | 3 | Residual factors |

The ledger case35-residual-factors-167.json.gz records the hashed input archive, all 351 primary and replay verdicts where completed, timeouts, budgets, transfer witnesses, and surviving indices.

Candidates 1201 and 1208, previously UNKNOWN, both reached matching empty frontiers with the 720-second per-pass budget. The two independent traversals gave 3,049 / 13,985 / 0 successor banks for 1201 and 2,965 / 2,966 / 0 for 1208. Cached single-row covers and checking the simultaneous bound before expanding conjunctions suffice for these two replays. The subsequent batches also exercise the new residual-factor decomposition.

Three short-budget timeouts were retried with residual-factor replay, two workers, depth six and 180 seconds per pass. Both searches excluded each grant. The successive bank counts were 226 / 2,868 / 185 / 0 for 1246, 288 / 2,588 / 241 / 0 for 1291, and 288 / 792 / 0 for 1301. The ledger retains each original UNKNOWN as well as the retry.

The final three-worker batch produced 146 of its 147 records. With only 2391 missing and no result after the wall-clock budget for both passes, the pool was interrupted. The recorded verdict for 2391 comes from a separate one-worker rerun with the same depth and per-pass limit. The original attempt contributed no exclusion.

## Outcome

147 newly excluded and 204 still UNKNOWN out of the previous 351. This leaves 204 out of the original 2,905 first-OR representatives. No concrete donor transfers added an exclusion. Next unresolved index is 1479. All four initial batches yielded 144 distinct exclusions; the three longer retries added three distinct exclusions. This is a restricted numerical exclusion. The unrestricted 63-gate existence question remains open.

## Kernel check

The first checker process exited 137 before reaching a verdict. The standalone retry rejected the statement fixture at line three. The bare local name `over` was not accepted by the verifier's term parser. The corrected fixture uses `fromBank` for the same predicate. A separate Lean example with the fixture as its type elaborated using the original theorem directly. The proof file did not change during these retries.

Final result from the pinned Lean 4.36.0 repository checker: **ACCEPTED (check)** for PEqualNP.Research.PlaneResidualPivotFactors, 2,154 constants kernel-rechecked, axioms propext and Quot.sound. The manifest has one research source matching the fork and 94 definition hashes matching upstream 62c099fac019a3682fdd6daeebad24f9048b5769. Reproduce with `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneResidualPivotFactors.lean research/statements/PlaneResidualPivotFactors.txt check`. [Single-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/62c099fac019a3682fdd6daeebad24f9048b5769...seankim96:research/l-meta-2625-residual-pivot-factors), fork commit 599454448954bf3611412c8e8f9a381ae47f3a52. No upstream PR was opened for the set-aside unit.
