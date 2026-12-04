# L-meta-2625 · Case 35 · First OR 1900

The exact numerical replay closes first rank 1900 of the 17-gate case-35 prefix. Of the 146 first representatives in the parent checkpoint, 145 remain, beginning with 1903. The unrestricted question about 63 gates is open.

At 17:31 KST the public desk showed three live reductions; the project data marked the target as a conjecture. The desk returned no lease for the exact unit (“not open”). No lease was renewed or released. We checked 243 fork branch heads, starting at research commit `1383a3fd7644a26f0515e7bf3053e40fa2776f73`. The account had no open upstream PRs. Both #7762 and #8170 had merged with accepted checks and no pending change request.

## Closing the first rank

The fixed 17-gate prefix leaves 43 wires and a 46-gate suffix. Fix 19 guard reads, with 17 suffix ANDs reading the guard, 10 other ANDs and 19 suffix ORs. Test all 52 positive and 468 negative rows. Free conjunctions and sharing relax the search. The first OR grant is w14 OR (w9 AND w21). Before the second OR, negative pivots 48 and 377 each need 19 terms to cover the positives with terms false there.

After two ORs, at most 17 ORs remain. Every pivot still requiring 18 terms forces all 17 ORs to be false on it. Together, such pivots need a cover of all positives with at most 18 terms false at every tight pivot. On 2,904 of 2,905 maximal second grants, exact joint cover minima range from 25 to 45. Every one has a packing certificate, and 24 shared certificates suffice. The remaining second rank 410 agrees on all 520 tests with previously excluded first rank 1584. The factors for 1900 use original wires, so exchanging the grants closes the case.

## A necessary input condition for any extended bank

For each of the six negative rows 46, 48, 198, 200, 377 and 379, the theorem stores 19 selected positive rows on the original 43 wires. Every original coordinate shared by two selected positives is true on their pivot. Suppose a monotone circuit rejects that pivot, accepts the 19 positives and uses at most 17 ORs. Then some additional input coordinate must be false at the pivot and true on at least two of the selected positives. The theorem permits arbitrarily many additional coordinates and gives a witness strictly below the circuit input width.

For the proof, truncate each row to the circuit width. If no additional input distinguishes the pivot in this way, the pairwise intersection of the truncated positives is contained in the truncated pivot for every pair. The 19-row packing forces at least 18 ORs. Lean checks the original 43-coordinate premise for all six lists.

With exactly two grants, a pair is excluded if it leaves at least one of the six pivots with neither grant providing the required coordinate. Each ordered pair is tested once against the union of the six exclusions. Across the 146 initial ranks and 430,414 ordered first/second representatives, 168,373 pairs from 68 first ranks are excluded. For first rank 1900 the count is 2,481 of 2,905. No whole first rank is closed by these six lists alone.

On this frontier the previous two-grant theorem covers 17,214 pairs. Direct intersection finds 5,510 covered by both tests. Thus 162,863 current exclusions fall outside the previous two-grant test, and the two tests together cover 180,077 distinct pairs. This comparison is limited to the two stated tests. The concrete pair counts are checked by Python, while Lean checks the necessary condition for every eligible extended input bank.

## Reproduction and budgets

Exact cover DP used four workers, batches of 12 and no timeout. Each packing search had a 20,000-node cap. The six lists were found from 468 negative pivots; the result uses the returned witnesses only. The column screen and overlap replay have no timeout. No projected or raw job remained after the exchange. Their configured budgets were 20 seconds per projected traversal and 120 seconds per raw replay, with timeout classified as UNKNOWN.

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1900-complete-193.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSixPivotGrantCollision.lean research/statements/PlaneSixPivotGrantCollision.txt check
```

The full replay returned 2,904 residual exclusions, one exchange, zero projected jobs and 145 remaining first choices. All three regression tests passed. Lean 4.36.0 and the repository checker returned **ACCEPTED (check)** for the six-pivot theorem. The kernel re-checked 2,192 constants and all manifest hashes matched the submitted file and the 94 definition modules at base `6b04ede664e675282ab95641eba2155947b81f51`. Fork commit `9b3fd81a2d5cd866388d2dd16a54299ca6268273` has a verified [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/6b04ede664e675282ab95641eba2155947b81f51...seankim96:research/l-meta-2625-six-pivot-grant-collision). No new upstream PR was opened because the supporting lemma concludes a necessary condition for the fixed prefix. The posted unit asks for unrestricted 63-gate existence, and its three reduction slots are occupied.
