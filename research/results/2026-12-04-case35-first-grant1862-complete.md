# Case 35, first OR 1862

The [public unit record](https://data.pequalnp.com/data/lemma/L-meta-2625.20e5c8a55a15.json) still marked the unrestricted 63-gate existence statement conjectural in the 02:33 KST map on 4 December. The last confirmed desk status was set aside. No lease was acquired. The fork showed 227 prepared branch heads and no open upstream PR by seankim96. Both #7762 and #8170 were merged with no requested reviewers. The starting research commit was `2e1bd96f431c11fbc6604753b349372db89e74b3`.

## Numerical completion

Case 35 fixes a 17-gate prefix, 43 available wires and 19 guard reads overall. Its 46-gate suffix budgets 17 guard-reading ANDs, 10 other ANDs and 19 ORs. The relaxation allows free ANDs and arbitrary sharing. On all 52 positive and 468 negative test rows, representative 1862 equals prefix wire 11 OR wire 21. On the resulting 44-wire bank the largest singleton cover number is 19, attained by negatives 48 and 377. This rules out an AND-only completion. There are 2,975 maximal second-OR representatives, each leaving 17 ORs.

| Exclusion method | Second representatives |
|---|---:|
| Exact simultaneous cover above 18 | 2,969 |
| Exchange with a previously excluded first representative | 3 |
| Projected continuation search | 3 |

The residual search now retains every singleton with cover number **at least** 18. A singleton above 18 alone exceeds the capacity of 17 ORs. Two exact cover implementations agree and all 2,969 certificates were independently checked. Of those certificates 44 use one pivot, 2,908 use two and 17 use three. The exchanges, from second rank to earlier first rank, were 420 → 1201, 426 → 1584 and 454 → 1594. Each donor matches the second word on the full test set, and the first OR uses only prefix wires.

The three projected frontiers were 204, 0 for rank 435, 200, 0 for rank 519, and 201, 181, 0 for rank 642. Primary search, independent replay and unfactorized replay agreed. Exact cover used four workers, batches of twelve and no timeout. Certificate search used 20,000 nodes per query. Projections retained all positives and the 48 negatives with the largest singleton covers, breaking ties by row index. Each primary traversal and replay had a depth cap of four and 20 seconds per rank, with five workers limited to 850 MiB each. Raw replay used two workers and 45 seconds per rank. The full audit reproduced the saved decisions and all three regression tests passed. Timeouts count as UNKNOWN. Both projected passes and all three raw replays finished.

**Numerical verdict:** EXCLUDED for first OR 1862 in case 35. There are 161 unexcluded first representatives, beginning at 1863. The unrestricted 63-gate question remains open.

## Auxiliary wires that preserve a packing

Consider positive rows packed around a negative pivot, meaning any base wire true on two different packed rows must also be true at the pivot. Supply any number of additional wires. If every additional wire that is false at the pivot hits at most one packed positive, the same packing still holds. For a fan-in-two monotone circuit separating these rows, the number of packed rows is at most one plus the number of OR gates. This theorem permits arbitrary sharing and places no limit on AND gates.

For the bank after first OR 1862, independent clique searches found 19 packed positive rows at each of negatives 48 and 377, using a cap of one million nodes per query. Their joint cover number is also 19. A joint 20-point clique search finished with NO_PACK for those two pivots. Either 19-point packing proves at least 18 further ORs whenever the second wire preserves it. Among 2,975 second choices, 1,141 are true on at least one pivot. Another 1,410 are false on both and meet the sparsity condition on a packing. Thus two fixed certificates cover 2,551 choices. The other 424 require separate evidence from the numerical completion. These counts overlap the exclusion table above.

Rank 771 is wire 30 OR wire 42 on the 44-wire bank. It is false on both pivots and hits exactly one packed positive at each. The concrete Lean file specializes the new theorem to both packings and to rank 771. The general finite-bank classification is audited in Python. The numerical ledger retains each rank, its disposition, the packing witnesses and the ordered bank hashes.

## Reproduce

```sh
p=research/results/case35-grant1862-complete-177.json.gz
python research/order3_case35_grant1599_completion.py --checkpoint "$p" --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneAuxiliaryPackingBound.lean research/statements/PlaneAuxiliaryPackingBound.txt check
(cd lean && lake env lean ../research/PlaneGrant1862AuxiliaryExample.lean)
```

The repository checker on pinned Lean 4.36.0 returned **ACCEPTED (check)** against the auxiliary-wire theorem's research statement. It rechecked 2,184 constants using propext, Quot.sound and Classical.choice. All 94 definition hashes matched upstream `efcdf75f9fc9e860012dd8c60f1ea9c270fae483`. Both concrete applications compiled. The previous 1861 checkpoint also reproduced with the generalized cover search. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/efcdf75f9fc9e860012dd8c60f1ea9c270fae483...seankim96:research/l-meta-2625-auxiliary-packing-bound) contains only the checked research theorem at `6102b79e00bf884f2e58099dc624b6f7e05c8f38`. The desk accepts PRs proving its recorded unit statements, so this intermediate result is preserved on the fork.
