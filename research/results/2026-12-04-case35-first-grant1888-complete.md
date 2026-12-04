# L-meta-2625 · Case 35 · First OR 1888

Starting commit: `2e826a359a5ab1537020d3db5c9c125cddd57726`. The December 4 project snapshot at 13:27 KST listed the unrestricted 63-gate question as a conjecture. The exact-unit desk request returned a null gap (“not open”), with three live reductions shown on the row. No lease was issued. The fork had 239 branch heads. The author had no open upstream PRs. PRs #7762 and #8170 were merged with accepted checks and no outstanding reviewer requests.

## Fixed branch

Case 35 fixes a 17-gate prefix with 43 available wires. The 46-gate suffix has 19 ORs, 17 guard-reading ANDs, 10 other ANDs and 19 guard reads. The relaxation allows free conjunctions and sharing. First grant 1888 is w14 OR (w5 AND w17), exposing wire 43. With these 44 inputs and all 52 positives, each of negatives 46 and 379 alone requires 19 pivot-false terms. The two-pivot theorem below rules out finishing without another OR.

After a second OR only 17 ORs remain. On each negative requiring exactly 18 terms every remaining OR must be false. Covering all positives by conjunctions false on all those tight negatives would require at most 18 terms. For 2,904 of the 2,905 maximal second choices the exact joint minimum lies between 26 and 45. The audit also validates individual packing certificates and groups the exclusions under 32 reusable certificates. The remaining choice, second rank 410, agrees with previously excluded first rank 1584 on all 520 tests. First grant 1888 uses only original wires and can be taken after that grant. Numerical verdict: first 1888 excluded. 149 first choices remain, beginning with 1889. Unrestricted verdict: open.

## Exact native gate count before the second grant, on two negatives

On the 44-wire bank with first grant 1888 already available, use all 52 positives and just negatives 46 and 379. The minimum **total number of additional gates** for a monotone fan-in-two circuit is 19. The minimum number of additional ORs is 18. The two bounds have a common witness.

* A verified 19-positive packing at negative 46 forces at least 18 ORs.
* The true coordinates of positive 51 are contained in the union of the two negatives' true coordinates. With only OR gates, every wire that is true on positive 51 must be true on at least one of the two negatives. The proof propagates that implication through each gate, including default-false out-of-range reads. Thus at least one AND is necessary even if arbitrarily many ORs are available.
* One AND computes w12 AND w25. Eighteen binary ORs join that term with wires 2, 3, 5, 11, 16, 0, 4, 18, 19, 8, 10, 21, 22, 23, 24, 13, 14 and 7. Lean evaluates the native circuit on all 54 labeled rows. Numerical replay on the full table finds it rejects only negatives 46 and 379. The other 466 negatives prevent it from solving the original problem.

The explicit upper-bound circuit does not read wire 43. Before selecting a second OR the suffix has 18 ORs available. It exactly attains that budget on these two negatives, so these rows alone cannot exclude first rank 1888. The branch exclusion uses the separate second-choice enumeration.

## Reproduction and budgets

The residual cover DP used four workers and batches of twelve, without a deadline. Packing search allowed 20,000 nodes per query. No projected depth-four jobs (20 seconds per traversal) or raw replay jobs (120 seconds per job) were needed. The joint witness was found by an exact cover DP on conjunctions of one or two columns; for two negatives, any clean conjunction can be weakened to one false factor per negative. The Lean witness verification does not rely on this optimization. No solver timed out.

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1888-complete-189.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1888TwoPivotOptimum.lean research/statements/PlaneGrant1888TwoPivotOptimum.txt check
```

For reuse, the audit also recomputes the 19-point pair condition at negative 46 and the OR-only obstruction at positive 51 for each of the 149 remaining first grants. Both conditions persist for 25, including 1889. The explicit upper bound uses only the 43 original wires. The ledger lists the 25 passing ranks for this numerical transfer check. It does not exclude any of them; for these ranks adding more negative rows is necessary to rule out a continuation.

Full numerical replay returned 2,904 residual exclusions, one exchange and zero projected jobs. All three regression tests passed. The pinned Lean 4.36.0 repository checker returned **ACCEPTED (check)** for the joint optimum. The kernel re-checked 2,259 constants. The source manifest matched the research module and the 94 definition modules at upstream `73949ee269cae5aa77a850abed6b89d28ec60add`. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/73949ee269cae5aa77a850abed6b89d28ec60add...seankim96:research/l-meta-2625-grant1888-two-pivot-optimum) holds the verified proof at `7f333040459df708a590d1a48bca8d3f7783fd8a`. The projection is a research lemma; no upstream desk-unit PR was opened.
