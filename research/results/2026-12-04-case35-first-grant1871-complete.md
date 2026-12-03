# Case 35, first OR 1871

The public project snapshot generated on 4 December 2026 at 07:24 KST lists [L-meta-2625](https://data.pequalnp.com/data/lemma/L-meta-2625.20e5c8a55a15.json) as a conjecture. The last confirmed desk disposition was set aside. This session held no lease. The fork had 232 branch heads and seankim96 had no open upstream PR. Both #7762 and #8170 were merged, accepted and had no actionable reviews. Work resumed at `050a77b27ee470ba9803f09e148aedd188f51f17`.

## Case exclusion

The 17-gate prefix supplies 43 wires. The 46-gate suffix has 17 guard-reading ANDs, 10 ordinary ANDs and 19 ORs, with 19 guard reads in total. The test relaxation grants free conjunctions and arbitrary sharing on 52 positives and 468 negatives. First representative 1871 is the OR of wires 15 and 21. After paying for it, 18 ORs remain. The maximum singleton cover is 19, attained on negative rows 46 and 379. Thus a conjunction cannot finish the circuit. The simultaneous cover on those two rows also has minimum 19.

Paying for a second OR leaves 17 ORs. Of 2,970 maximal second choices, 2,969 fail the tight-pivot cover test. Their simultaneous clean-cover minima range from 21 to 44, exceeding the allowance of 18 terms. Every exclusion has a packing witness. There are 130 one-pivot, 2,767 two-pivot and 72 three-pivot certificates. A set of 32 certificates suffices when reused and checked on each assigned bank. The remaining second choice 459 equals previously excluded first choice 1584 on all 520 rows. The original OR can be evaluated after the donor because both operands are prefix wires. This exchange excludes the last choice. No projected continuation search was needed.

The ledger leaves 156 first representatives, starting with 1874. The full 63-gate question remains open. Exact residual cover used four workers, batches of twelve and no deadline. The certificate search allowed 20,000 nodes per query. All required witnesses were found.

## What the two tight rows can enforce

We tested how many negatives a disjunction of at most 19 conjunctions can reject while accepting all 52 positives and rejecting both rows 46 and 379. The optimum in this 44-wire DNF model is **eight negative rows**, including the two mandatory ones.

For each additional negative, compute the exact minimum cover simultaneously rejecting it and the two mandatory negatives. Of 466 possible additions, 452 individually require more than 19 terms. Among the remaining 14 additions, monotonicity of the minimum cover allows a compact exhaustive audit. Five maximal feasible sets and 53 minimal infeasible sets classify all 16,384 subsets. Exactly 129 are feasible, including the empty addition. The audit directly recomputes the cover on each boundary set, then verifies that every subset lies on exactly one side. The five maximal sets of additional row indices are:

| Extra negatives | Count |
|---|---:|
| 44, 47, 106, 377, 378 | 5 |
| 47, 106, 199 | 3 |
| 76, 106, 349, 377, 387, 393 | 6 |
| 196, 199, 374, 420, 429 | 5 |
| 349, 374, 377 | 3 |

The winning eight-row set is unique. The upper bound on the number of rejected negatives applies to the 19-term DNF class under these two mandatory-row constraints. A general shared circuit can have different intermediate OR values on other negatives.

The explicit witness was found by partitioning the positives into 19 blocks, using their common wires for conjunctions and simplifying factors. The search used seed 1871 and a budget of 160,000 randomized proposal iterations. The subsequent exact cover classification used no deadline. The ledger records the blocks, simplified terms and the 19-point packing used for the circuit lower bound. The audit reconstructs the 22 native gates and their truth tables.

## Native circuit optimum on the projection

On the 52 positives and the eight selected negatives, the least OR count among all fan-in-two monotone circuits is exactly **18**. The Lean proof constructs a circuit with 4 binary ANDs and 18 binary ORs and verifies its evaluations. Its lower bound uses the size-19 positive packing at row 46. The matching lower bound is for OR count. The value 22 is the total gate count of the exhibited circuit. On the full 520 tests, direct evaluation shows that this witness accepts the other 460 negatives.

## Reproduce

```sh
p=research/results/case35-grant1871-complete-182.json.gz
python research/order3_case35_grant1599_completion.py --checkpoint "$p" --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1871ProjectedOptimum.lean research/statements/PlaneGrant1871ProjectedOptimum.txt check
```

Final verdict: **ACCEPTED (check)** for PlaneGrant1871ProjectedOptimum using pinned Lean 4.36.0, with 2,257 kernel-rechecked constants and propext, Quot.sound and Classical.choice. All 94 definition hashes matched upstream `7214bc49c62f4afd6bfa3a22381953787a09bb06`. An earlier monolithic proof produced a verifier fault (exit 137). The final proof separates the closed row evaluations and uses a bitmask packing check. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/7214bc49c62f4afd6bfa3a22381953787a09bb06...seankim96:research/l-meta-2625-grant1871-projected-optimum) contains the accepted version at `32460f7a4e9cc85999775e9edf2d042cf9f10767`. Full numerical replay and three regression tests passed.
