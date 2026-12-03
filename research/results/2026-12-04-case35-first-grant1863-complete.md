# Case 35, first OR 1863

On 4 December 2026 the 03:10 KST [public project snapshot](https://data.pequalnp.com/data/lemma/L-meta-2625.20e5c8a55a15.json) continued to list L-meta-2625 as a conjecture. Its last confirmed desk disposition was set aside. This session held no lease. seankim96 had no open upstream PRs and the fork had 228 branch heads at the start. Both #7762 and #8170 were merged with accepted checks and no actionable reviews. The predecessor was `ff11e2707bc5873498b26b8ee66f2082e83f718d`.

## Numerical exclusion

The 17-gate prefix leaves 43 wires. The 46-gate suffix budgets 17 guard-reading ANDs, 10 ordinary ANDs and 19 ORs, with 19 guard reads in total. The relaxation grants free ANDs and arbitrary sharing. On the 52 positives and 468 negatives, first representative 1863 is the OR of prefix wires 16 and 21. The singleton cover number is 19 on negative rows 48 and 200. Their joint cover number is also 19. An AND-only completion cannot work. There are 2,970 maximal choices for the second OR, after which 17 ORs remain.

| Disjoint reason | Second ORs |
|---|---:|
| Exact simultaneous cover greater than 18 | 2,967 |
| Exchange with an excluded first choice | 1 |
| Projected continuation search | 2 |

Two exact cover DPs agree. The tight negatives require more than 18 simultaneous terms for 2,967 choices (minimum 21 and maximum 42). Second rank 459 matches previously excluded first rank 1584 on the 520 rows. The prefix expression for 1863 can be evaluated after that donor. Second ranks 468 and 552 each have frontier sizes 264 and 0 on their respective projections. Independent factorized and unfactorized replays agree.

The exact cover run used four workers in batches of twelve, without a deadline. Packing search allowed 20,000 nodes per query. For each projection, all 52 positives and the 48 negatives with highest singleton cover numbers were retained, breaking ties by row index. Primary search and independent replay each had 20 seconds per rank, depth four and five workers with 850 MiB per worker. The additional unfactorized pass allowed 45 seconds per rank with two workers. A timeout is UNKNOWN. All three traversals finished for both ranks. The full audit reproduced the saved results. There are **160** unresolved first choices, beginning at **1867**. The unrestricted 63-gate existence question remains open.

## Sharing witnesses across second choices

There were 357 distinct saved certificates across 2,967 ranks. A witness transfers if each pair of packed positives still has some allowed negative that contains their common input bits after the new wire is added. The bitset implementation classifies all second wires simultaneously, then greedily selects certificates covering the largest remaining number of ranks. A separate direct verifier checks the actual 45-wire bank for every assigned certificate and rank. The resulting 33 certificates cover all 2,967 ranks. The certificate from rank 75 alone covers 2,322 on negative row 48. Minimality of the 33 was not tested. The ledger stores the source rank for each group and its exact members.

An independent two-pivot check used fixed size-19 singleton packings at negatives 48 and 200, with a one-million-node cap per search. Of the 2,970 second wires, 1,137 are true on at least one pivot. Of those false on both, 1,409 hit at most one packed positive on at least one packing. These 2,546 exclusions overlap the main table.

## Joint cover criterion in Lean

For any list of Boolean input columns and any nonempty set of negative rows, consider covers of the positive rows by conjunctions of those columns, each rejecting the selected negatives. If every negative individually requires more than k terms, and the selected negatives jointly require more than k+1, every separating fan-in-two monotone circuit needs at least k+1 OR gates. ANDs and sharing are unrestricted. To see the joint constraint, suppose a circuit has at most k ORs. An OR true on an individual negative would give a cover there with at most k terms. Thus all its OR gates are false on every selected negative. Pulling the output back across them gives a simultaneous cover with at most k+1 terms.

For the 2,967 exact-cover exclusions, k is 17. The theorem proves the general inference on the native circuit model. The finite cover values and correspondence to the enumerated banks were computed and replayed in Python.

A separate Lean example verifies the criterion on five positive cycle vertices, five edge-incidence input wires and one all-false negative. A clean conjunction covers at most two neighboring vertices. Two such terms cannot cover all five. The example proves that at least two OR gates are necessary, and checks an explicit two-OR circuit on all six rows. It also checks that every triple has two vertices hit by the same edge. Thus a singleton pairwise packing has size at most two on this example, while the exact cover requires three terms.

## Replay

```sh
p=research/results/case35-grant1863-complete-178.json.gz
python research/order3_case35_grant1599_completion.py --checkpoint "$p" --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneJointCoverOrBound.lean research/statements/PlaneJointCoverOrBound.txt check
(cd lean && lake env lean ../research/PlaneOddCycleJointCoverExample.lean)
```

Pinned Lean 4.36.0 returned **ACCEPTED (check)** for the stated research criterion and rechecked 2,182 constants using propext, Classical.choice and Quot.sound. All 94 definition hashes matched upstream `69743fe7f35b938ac92001f383c1c47c9c451758`. The five-cycle example compiled with the pinned toolchain, and all three regression tests passed. The [single-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/69743fe7f35b938ac92001f383c1c47c9c451758...seankim96:research/l-meta-2625-joint-cover-or-bound) adds only the theorem at `69dcf052a5f20435903d13408c2b3f92a00248f0`. The project accepts unit proofs through PRs. The intermediate theorem and numerical checkpoint are preserved on the fork.
