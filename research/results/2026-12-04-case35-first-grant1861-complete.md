# Case 35, first OR 1861

The project map at 01:22 KST on 4 December 2026 still listed L-meta-2625 as conjectural. The desk returned `not_open / set_aside`. This run held no lease. The fork had 226 branch heads. Both upstream PRs [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were merged with accepted checks. The account had no open upstream PRs. The preceding cumulative checkpoint was `f5b1b8445d10af33514b9e915a3d502d8658d9b9`.

## First OR 1861 is excluded numerically

Case 35 has a fixed 17-gate prefix with 43 available wires and 19 guard reads overall. Its 46-gate suffix budgets 17 guard-reading ANDs, 10 ordinary ANDs and 19 ORs. The search allows unrestricted ANDs and sharing. On 52 positive and 468 negative test rows, first representative 1861 equals the OR of prefix wires 8 and 21 (zero-based). It leaves 43 negatives at singleton cover number 18. An AND-only completion is impossible. After fixing the second OR, 17 ORs remain.

| Reason for exclusion | Second OR representatives |
|---|---:|
| Exact simultaneous cover exceeds 18 | 2,970 |
| Exchange with a previously excluded first OR | 3 |
| Projected search exhausts its frontier | 2 |
| Total | 2,975 |

Two exact cover implementations agree. Each of the 2,970 exclusions also has an independently validated packing certificate. Of these, 2,925 use two negative rows, 44 use three and one uses four. The exchange donors are 421 → 1246, 426 → 1584 and 455 → 1595 (second rank → previously excluded first rank). Each donor reproduces the second wire on all 520 rows. The fixed OR of prefix wires 8 and 21 can therefore be computed second.

Ranks 435 and 519 used the 52 positives and the 48 negatives with largest individual cover numbers, breaking ties by row index. Their successive frontier counts were respectively 324, 298, 0 and 323, 297, 0. Primary search, independent replay and unfactorized replay agreed for both. Each starting maximum was 18, above the depth cap of four.

Exact cover used four workers in batches of twelve with no timeout. Packing search allowed 20,000 nodes per query. Primary and replay traversals each had 20 seconds per rank, five workers and an 850 MiB address-space limit per worker. The unfactorized replay had two workers under the same memory cap and 45 seconds per rank. A timeout is UNKNOWN. Every rank has a completed exclusion and both raw replays returned matching frontiers. Full recomputation reproduced the ledger and all three regression tests passed.

The cumulative list goes from 163 to **162** open first representatives. The next is **1862**. This is a numerical exclusion in the fixed case on the recorded tests. Existence of an unrestricted circuit with at most 63 gates remains open.

## Packing capacity of one OR signature

The new Lean theorem applies at any input width or OR count to monotone native circuits of fan-in at most two. For each input record one Boolean per OR gate. Take a group of negative rows with identical signatures. A packing is a set of positive rows for which each pair's common input bits are contained in at least one negative row from the group. If the signature contains f false bits, any such packing has size at most f+1. The same assignment of signatures must satisfy this constraint simultaneously for every group and every packing. AND gates and wire sharing are unrestricted.

In particular, for t ORs, a joint packing of size m bounds the number of true bits in its group's signature by t+1−m whenever such a circuit exists. The earlier coloring obstruction treated rows admitting at most one true OR. The new statement also applies when two or more bits can be true.

The concrete Lean application instantiates the new theorem on first OR 1861 and second OR 486. On this 45-wire bank, negative rows 244, 250, 251 and 254 each admit an 18-positive packing. If the continuation had at most 17 ORs, each row would force exactly 17 false OR outputs. Their joint 19-positive packing contradicts the common signature's capacity of 18. The resulting native circuit lower bound is **18 additional ORs for this bank**. The compiled example checks the four singleton packings and the joint packing with Lean's kernel.

## Reproduction

From the research branch, with the pinned Lean environment and dependencies:

```sh
p=research/results/case35-grant1861-complete-176.json.gz
python research/order3_case35_grant1599_completion.py --checkpoint "$p" --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlanePivotSignatureCapacity.lean research/statements/PlanePivotSignatureCapacity.txt check
(cd lean && lake env lean ../research/PlaneGrant1861SignatureExample.lean)
```

The repository's pinned Lean 4.36.0 checker returned **ACCEPTED (check)** against the general research statement, rechecking 2,183 constants with propext, Quot.sound and Classical.choice. All 94 definition hashes matched upstream `48096fbf107c7d1472b30cbed6f96bc671ba2904`. The concrete example compiled independently and its seven literal lists matched the reconstructed 45-wire bank and saved packing witnesses.

The desk has set aside the unit. Its original statement remains unresolved, so this research theorem is on the fork. The [single-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/48096fbf107c7d1472b30cbed6f96bc671ba2904...seankim96:research/l-meta-2625-pivot-signature-capacity) adds only the theorem at `7dbfed76b6240cf03b525fea91c09e87e3c310a2`.
