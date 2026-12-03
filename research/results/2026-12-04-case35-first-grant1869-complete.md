# Case 35, first OR 1869

The 05:27 KST [4 December project snapshot](https://data.pequalnp.com/data/lemma/L-meta-2625.20e5c8a55a15.json) lists L-meta-2625 as a conjecture. Fork parent `075c26e0d0d4c7a8141124a36a5fdf7f2756d4cb` leaves 159 first choices. At session start the fork had 230 branch heads. seankim96 had no open upstream PRs. Both #7762 and #8170 were merged with accepted checks and no actionable review. Last confirmed desk disposition was set aside. This session held no lease.

## Numerical exclusion of first choice 1869

The 17-gate prefix leaves 43 wires and a 46-gate suffix with 17 guard-reading ANDs, 10 ordinary ANDs and 19 ORs, under the 19-total-guard-reads constraint. Grant free conjunctions and arbitrary sharing on the 52 positive and 468 negative tests. First OR 1869 combines wires 10 and 21. At this point the maximum singleton cover is 18 on 36 negatives, so an AND-only finish is impossible. Paying for a second OR leaves 17 ORs. The three disjoint reasons below exhaust all 2,974 maximal second choices.

| Exclusion | Count | Evidence |
|---|---:|---|
| Tight negatives have simultaneous cover greater than 18 | 2,967 | Exact cover minima 19 through 45. All have directly checked packing witnesses. |
| Exchange with already excluded first choices | 5 | Second ranks 454, 455, 460, 488 and 489 equal first ranks 1201, 1246, 1584, 1594 and 1595, respectively, on all 520 rows. Both inputs of first choice 1869 can be read from the prefix after the exchange. |
| Empty projected frontier | 2 | Second ranks 469 and 552 gave successive frontier sizes 324, 0 and 323, 0 respectively. Primary, replay and unfactorized traversal agree. |

Exact residual cover used four workers and batches of twelve without a deadline. Packing search allowed 20,000 nodes per query. Of the 2,967 packing witnesses, 2,846 use two pivots and 121 use three. Twelve witnesses suffice to cover these ranks, with the one from second rank 458 applying to 2,219 ranks. Each reuse was tested on its own bank. At rank 458 the concrete Lean example checks that 18 further ORs are necessary, given the packed negatives and all 52 positives.

Each projected search kept all positives and the 48 negatives with greatest singleton cover, with ties broken by index. Primary and replay had 20 seconds per rank, depth four and five workers limited to 850 MiB each. The unfactorized replay had 45 seconds per rank with two workers. No timed-out rank was counted. The numerical ledger now leaves 158 first choices, beginning with 1870. The unrestricted 63-gate question remains open.

## Why the pivot product computes the exact cover test

A conjunction false on every selected negative must have a false factor on each. Choosing one such factor per negative weakens the conjunction, preserving every positive it accepted. The new term still rejects each selected negative. Applying this construction term by term preserves the term-count budget. Conversely, every term in the product enumeration already rejects all selected negatives. The Lean theorem proves equivalence for every term budget, including an empty list of pivots or positives. It justifies forming candidate supports by intersecting one pivot-false wire per pivot. Its scope is the clean-cover step; the finite search also uses circuit bounds and branch enumeration.

## Prefix symmetry check

To test whether permuting the current bank wires and rows could remove multiple branches together, form a bipartite graph with an edge at each true wire/row incidence. Start with three vertex colors for wires, positive rows and negative rows. Refine by the old color and multiset of neighbor colors. The successive color counts in those three parts are (7,6,11), (41,10,26), (41,52,468), (43,52,468). Each vertex is then uniquely colored. Since every type-preserving automorphism preserves those colors, the 43-wire bank on these rows has only the identity permutation of this kind.

## Replay

```sh
p=research/results/case35-grant1869-complete-180.json.gz
python research/order3_case35_grant1599_completion.py --checkpoint "$p" --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlanePivotProductCover.lean research/statements/PlanePivotProductCover.txt check
(cd lean && lake env lean ../research/PlaneGrant1869Second458.lean)
```

The concrete example uses the research branch's PlanePivotPackingOrBound module. The separately prepared one-file theorem uses only upstream imports.

Pinned Lean 4.36.0 returned **ACCEPTED (check)** for PlanePivotProductCover. The kernel rechecked 2,150 constants using propext, Quot.sound and Classical.choice. All 94 definition hashes matched upstream commit `d3ed89e17a45454adedbce5f8f8ec9c9c2ebe3b3`. The concrete rank-458 instance compiled. The full numerical replay and three regression tests passed. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/d3ed89e17a45454adedbce5f8f8ec9c9c2ebe3b3...seankim96:research/l-meta-2625-pivot-product-cover) contains the checked research theorem at `bb87f3a0ccf46751f58db497c893c39fa84eb389`.
