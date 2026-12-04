# L-meta-2625 · Case 35 · First OR 1903

First rank 1903 is excluded in the fixed case. The numerical frontier goes from 145 first representatives to 144, beginning at 1909. The unrestricted 63-gate existence question remains open.

On December 4 at 18:26 KST the desk listed the exact unit with three live reductions. Project data classified the claim as a conjecture. The exact-unit request returned no lease (“not open”). We checked 244 fork heads, including research parent `8b2de7799193b0cc1070808e21f3653f85093837`. The account had no open upstream PRs; #7762 and #8170 were merged with accepted checks and no outstanding review requests.

## First-rank exhaustion

Use the fixed 17-gate prefix and 19 physical guard reads in case 35. The 46-gate suffix permits 19 ORs, 17 guard-reading ANDs and ten other ANDs. All 52 positive and 468 negative inputs enter the replay. In the relaxed search conjunctions and sharing are free. The first OR has value w14 OR (w9 AND w22). On the resulting 44-wire bank the positive cover costs 19 terms at each of negative pivots 46 and 198.

Charging a second OR leaves 17 ORs. Every pivot still requiring 18 terms forces every remaining OR to be false there. These pivots together then require a clean cover using at most 18 terms. The exact joint minimum is 25 to 45 for 2,904 of the 2,905 maximal second grants. Each has its own packing certificate; 30 shared certificates suffice. Second rank 410 matches previously excluded first rank 1584 on all 520 tests. The factors of 1903 are available on the original bank, so exchanging the grants excludes 410.

## Reusing an OR lower bound after changing input coordinates

The general Lean theorem starts with a packing of k positive indices for each negative pivot, and a joint packing of k+1 indices. Each pair in a packing has a pivot containing all coordinates true on both positives. For each transformed input coordinate, select a conjunction of original coordinates that is true whenever that input is true on a positive. On each selected negative, truth of the conjunction must imply truth of the transformed coordinate. These two inclusions suffice for the transformed bank to retain the k-OR lower bound. The theorem allows any finite target width and any number of selected negatives.

Indeed, a conjunction true on two positives is true on any original witness pivot containing their common coordinates. The **same pivot** therefore witnesses their common transformed bits, even when several new input wires are involved. The proof transports both the individual and joint packings and applies the circuit OR bound.

For one concrete grant, intersect the original 43-bit rows of all positives that the grant accepts. This gives the strongest conjunction accepting all those positives. For a negative pivot with a true conjunction and false grant bit, the transfer fails at that pivot. The empty conjunction is allowed. The replay separately checks both grants against every pivot in each certificate. Original coordinates satisfy the transfer by selecting their own single bit.

## Coverage on the incoming frontier

Discovery returned six singleton certificates and 2,253 two-pivot certificates. Of 468 negative pivots, 76 had an 18-positive packing, and six of these had a 19-positive packing. Among the other 70 pivots, 2,253 of 2,415 pairs had a joint 19-positive packing. Each graph search had a 20,000-node cap. Discovery returned no UNKNOWN. An unsuccessful packing search does not certify the existence of a circuit.

| Screen | Excluded ordered grant pairs |
| --- | ---: |
| Six-pivot collision test from the previous run | 165,892 |
| Conjunction transfer | 244,061 |
| Intersection | 92,311 |
| Conjunction transfer only | 151,750 |
| Union | 317,642 |

The denominator is 427,509 ordered representatives across 145 first ranks before closing rank 1903. The transfer covers some pairs at every first rank. On rank 1903 alone the two screens cover 2,695 of 2,905 pairs (2,481 previous, 1,482 transfer, 1,268 overlap). The exact-cover and exchange replay closes the whole rank. The two screens leave 109,867 ordered pairs unchecked by either screen on the incoming frontier. All counts compare the same ordered representatives and count a pair once per screen. They are computational applications of the general theorem.

## Reproduction

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1903-complete-194.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneConjunctionPackingTransfer.lean research/statements/PlaneConjunctionPackingTransfer.txt check
```

Exact residual DP used four workers, batches of 12 and no timeout. Packing searches allowed 20,000 nodes per graph. Numerical transfer replay used four workers without a timeout. After the exchange there were no projected or raw jobs; their configured budgets were 20 seconds per projected traversal and 120 seconds per raw replay. Timeout is UNKNOWN.

Full replay reproduced the discovery statistics, certificates, both screens and rank-level exclusions. Three regression tests passed. Pinned Lean 4.36.0 and the repository checker returned **ACCEPTED (check)** for the general transfer theorem. The kernel re-checked 2,188 constants. Manifest hashes matched the new file and 94 upstream definition modules at `7094e9b8f89cd7fc6b2394521d5a5e36dceb3d44`. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/7094e9b8f89cd7fc6b2394521d5a5e36dceb3d44...seankim96:research/l-meta-2625-conjunction-packing-transfer) points to fork commit `57164619ed796bdebd3dd26fe89faa8bfb53b3c9`. The supporting theorem concludes a conditional OR lower bound. The exact unit asks for unrestricted 63-gate existence, and all three official reduction slots were occupied, so no upstream PR was opened. No lease was acquired or released.
