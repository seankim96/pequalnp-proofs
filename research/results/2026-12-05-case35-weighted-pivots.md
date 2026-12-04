# L-meta-2625 — Weighted pivot obstruction and Case 35 second ranks 1729–1882

Resume from checkpoint `0fa45fa970eac1224af638afca8814c07dc19473`. At 2026-12-04 17:17 UTC the project map still marked the unrestricted 63-gate question as a conjecture. The standard desk returned no lease for this unit. PRs #7762 and #8170 were merged, with no outstanding change requests. The account had no open upstream PR.

## Lean theorem

Fix nonnegative integer weights on negative pivots. Suppose every pivot admits a packing of k positives, meaning that for each pair a pivot contains all common input bits. At distinguished anchor pivots, assume a packing of k+1. Suppose every sublist with weight above a admits a (k+1)-packing, and every sublist containing all anchors with weight above b admits a (k+2)-packing. If the total pivot weight exceeds k·a+b, a monotone fan-in-two circuit separating the positives from the pivots must have more than k OR gates. AND gates and fan-out are unrestricted.

The proof applies the signature capacity theorem to split the pivot list into k ordinary colors and one exceptional color. Every anchor lies in the exceptional color. The list-filter sum identity counts the mass once across all colors. Each ordinary color contributes at most a, and the exceptional color contributes at most b. The hypothesis contradicts that total.

The repository checker returned **ACCEPTED (check)** on pinned Lean 4.36.0, rechecking 2,195 constants. The manifest hashes matched the proof and all 94 upstream definition modules at `b7f0b2e26e58c5decb6f4517b90869959b7cb6d3`. The result is a supporting theorem. The desk did not offer an eligible reduction or cut, so the standalone file is preserved on the fork. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/b7f0b2e26e58c5decb6f4517b90869959b7cb6d3...seankim96:research/l-meta-2625-weighted-pivot-obstruction).

## Search and replay

Fix the 17-gate prefix in Case 35, exactly 19 guard reads overall, and the suffix allocation of 20 ORs, 17 guard-reading ANDs and nine other ANDs. Fix the first suffix OR to (28,34). After the second OR, allow free conjunctions and unrestricted fan-out. The search uses all 52 positive and 468 negative rows.

| Next OR | Jobs completed | Choices | Surviving choices | UNKNOWN |
| --- | ---: | ---: | ---: | ---: |
| Third | 27 | 114,513 | 49 | 0 |
| Fourth | 49 | 213,771 | 0 | 0 |

For root 1729, rank 2516 alone survived the 4,199 third choices. All 4,278 fourth choices on that path failed. The continuation census closes all 27 selected second roots. There were no extra substitution transfers. Of the 118 previously open second roots, **91 remain, starting at 2011**.

A separate test applied the new theorem directly to all 49 third-level survivors, where k=17. Linear optimization proposed integer weights. Of the 49 paths, **31 had independently verified overweight certificates** and 18 returned NO_CERTIFICATE. For example, at (1752,3751) the mass was 67, against ordinary capacity 3 and exceptional capacity 6. The 17-OR budget would allow at most 57. The two methods overlap on these paths.

The discovery code enumerates maximal classes, uses a 15-second HiGHS LP budget, and recomputes the two capacities in integer arithmetic. The replay does not use the LP or the maximal class lists. It reconstructs the bank from ranks, transposes the raw rows, combines weights of identical pivot masks and checks every required single-pivot packing. It traverses subsets of the positive-weight support, starting with all anchors for the exceptional bound. A branch ends once its maximal possible remaining mass is within capacity or a sufficiently large packing has been exhibited. Every returned packing has its pairs checked against the raw masks. Across the 31 certificates this required 30,592 subset nodes and 14,874 checked packing witnesses.

Both searches used four workers and a 90-second wall budget per node or certificate. The weight replay also capped each clique call at 12,000 nodes and each certificate at 250,000 subset nodes. Any exhausted search is UNKNOWN. No call in these recorded batches timed out. NO_CERTIFICATE only describes this weight search. The concrete applications and full continuation exclusions are finite computational checks. The general weight theorem is kernel-checked. The unrestricted 63-gate question remains open.

All five existing Case 35 regression tests passed. Two nodes from each continuation level were replayed including their choice and exclusion hashes. The refactored partition checker replayed earlier root 1631 with one feasible partition and two UNSAT results using the pinned CaDiCaL. Changing the ordinary bound or the recorded mass to zero in the first overweight certificate caused the independent audit to reject it.

## Reproduce

From the research checkout run:

```sh
p=research/results
run=research/order3_case35_twenty_or_continuations.py
python "$run" --parent "$p/case35-twenty-or-frontier-201.json" --count 27 --verify "$p/case35-next-thirds-202.json"
python "$run" --expand "$p/case35-next-thirds-202.json" --count 49 --verify "$p/case35-next-fourths-202.json"
python research/order3_case35_continuation_frontier.py "$p/case35-twenty-or-frontier-201.json" "$p/case35-next-thirds-202.json" "$p/case35-next-fourths-202.json" | cmp - "$p/case35-twenty-or-frontier-202.json"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python research/order3_case35_weighted_obstruction.py "$p/case35-next-thirds-202.json" --count 49 > /tmp/case35-weights.json
python research/order3_case35_weighted_replay.py "$p/case35-weighted-thirds-202.json" | cmp - "$p/case35-weighted-audit-202.json"
PYTHONPATH=research python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneWeightedPivotObstruction.lean research/statements/PlaneWeightedPivotObstruction.txt check
```
