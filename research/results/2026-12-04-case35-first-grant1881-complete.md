# L-meta-2625 · Case 35 · First OR 1881

Starting checkpoint: `8b4fd85c91981f75ebef5634b5731df728ad24ba`. The [public assignment](https://data.pequalnp.com/data/lemma/L-meta-2625.20e5c8a55a15.json) was still a conjecture at 10:27 KST on 4 December 2026. The desk row showed three live reductions. A request for this unit alone returned a null gap (“not open”). No lease was acquired. The initial inventory had 235 fork heads and zero open upstream PRs by seankim96. Both #7762 and #8170 were merged with accepted checks and no actionable comments.

## Enumeration verdict

The case fixes 17 prefix gates exposing 43 wires, then 46 suffix gates with 17 guard-reading ANDs, 10 other ANDs, 19 ORs and 19 total guard reads. The relaxation allows arbitrary conjunctions and sharing. The first granted OR numbered 1881 is `w14 OR (w11 AND w15)` on 52 positives and 468 negatives. The maximum single-negative cover size after this grant is 19 (negative row IDs 48, 198 and 200); a single conjunction cannot finish. After two ORs the suffix can spend another 17 ORs.

All 2,905 maximal second choices were considered. For 2,904 choices, the joint minimum on tight negatives was between 27 and 45 terms, exceeding the allowance of 18. Packing witnesses were found for every such choice; 25 distinct certificates suffice after reuse. Choice 410 has the same 520-bit truth word as previously excluded first grant 1584. Both operands of OR 1881 are available from the prefix, so it can follow 1584 after exchanging the two grants. No projected-search job remained. The audit leaves 153 first representatives, beginning with 1884.

**Result:** numerically excluded in the specified case. Unrestricted 63-gate existence remains open.

## Exact OR counts on a fixed 20-row projection

Take the 19 positive indices in the joint packing from certificate 403 and negative row 48. The bank now consists of the 44 wires present after the first grant. Each wire that is false on row 48 hits at most one of these 19 positives, and each positive has a recorded wire that hits it alone and is false on row 48. The remaining input is one auxiliary Boolean wire.

Let h be the number of selected positives on which that auxiliary wire is true if it is false on row 48; set h = 0 if the wire is true on row 48. The optimal OR count on this projection is **18 − max(0, h−1)**, with unrestricted monotone fan-in-two ANDs available.

* Lower bound: keep all the points outside the pivot-false auxiliary support, plus one representative from that support if nonempty. Every pair of retained positives has all its common input bits present on the negative. The new Lean theorem handles any injection selecting k+1 distinct positive indices and any labeling of the extra bit satisfying this pair condition. Every separating monotone circuit then has at least k ORs. The proof checks the base input intersections in Lean and applies the pivot packing theorem.
* Upper bound: OR together the recorded singleton wires for the uncovered points and the auxiliary wire itself if the support is nonempty. A disjunction of t selected inputs uses t−1 binary ORs. These circuits are witnesses on the 20 selected rows.
* Applying this to all 2,905 second choices gives 2,257 with optimum **18** and 648 with optimum **17**. The first group violates the 17-OR budget on these 20 rows alone. The second group exactly meets the local budget; its full-test exclusions use the separate enumeration above.

The Lean checker validates the parameterized lower bound. The Python audit binds the transposed rows to the theorem, checks each selection and explicit disjunction on its labeled rows, and recomputes the minimum cover by an independent dynamic program for each auxiliary word. No classification outside the projection is required of the upper-bound witnesses.

## Reproduce

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1881-complete-185.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1881AuxiliaryPacking.lean research/statements/PlaneGrant1881AuxiliaryPacking.txt check
```

The residual DP used four workers, batches of twelve, no time limit. The certificate search budget was 20,000 nodes per query. All required certificates were found. The profile DP ran without a deadline. No timeout or UNKNOWN occurred. The numerical audit reported 2,904 residual exclusions, one exchange, zero projected jobs and 153 remaining representatives. Three regression tests passed.

Pinned Lean 4.36.0 with the repository checker returned **ACCEPTED (check)** for `PEqualNP.Research.PlaneGrant1881AuxiliaryPacking`. The kernel re-checked 2,187 constants. The manifest listed one research module and 94 definition files whose hashes matched upstream `68945e90434a8b62b2fbc7ed3d1403009b19c8a5`. The [single-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/68945e90434a8b62b2fbc7ed3d1403009b19c8a5...seankim96:research/l-meta-2625-grant1881-auxiliary-packing) preserves the checked lemma. No upstream PR was opened for this projection.
