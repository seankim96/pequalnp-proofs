# L-meta-2625 · Case 35 · First OR 1887

On December 4, 2026 the 12:22 KST project snapshot marked the unrestricted 63-gate existence question as a conjecture. The desk showed three live reductions and issued no lease for the exact unit. We started from fork commit `275519083c50492eb784b58095e5b057a02aaf2d`, checked 238 fork heads and found zero open upstream PRs by seankim96. PRs #7762 and #8170 were merged with accepted checks and no outstanding review requests.

## Numerical exclusion

The fixed prefix uses 17 gates on 26 inputs, exposing 43 wires. The suffix permits 19 ORs, 17 guard-reading ANDs, 10 other ANDs and 19 guard reads. The search grants free conjunctions and sharing. The first OR word at rank 1887 equals `w14 OR (w4 AND w17)`. A conjunction-only finish fails since rows 48 and 200 each require 19 pivot-false terms to cover the 52 positives. After a second OR there are 17 ORs left. On a row requiring 18 terms a separating circuit must have every one of its remaining ORs false. On the collection of such rows it therefore needs a joint clean cover of at most 18 conjunctions.

Of the 2,832 maximal second words, 2,831 have joint minimum between 26 and 44 terms. The remaining rank 407 agrees on all 520 rows with previously excluded first grant 1584. Grant 1887 uses only the original bank and is available after exchanging the grants. This closes first rank 1887 in the case-35 relaxation. There are 150 first representatives left, starting with 1888. The unrestricted question remains open.

## What two negatives decide

Each entry below counts maximal second words. Costs are minimum numbers of pivot-false columns needed to cover all 52 positives after granting the second word. Independent replay optimizes directly on each extended bank.

| Terms at row 48 | Terms at row 200 | Second words |
|---:|---:|---:|
| 19 | 19 | 2,321 |
| 19 | 18 | 99 |
| 18 | 19 | 100 |
| 18 | 18 | 312 |

The two rows individually rule out 2,520 distinct words. The joint test on those two rows rules out zero additional words. The full ledger excludes 311 of the remaining 312 by using further rows. Rank 407 requires the exchange.

## Sharp Lean bound for a family of 942 words

The certificates for the 2,831 direct exclusions group into 23 shared packings and 202 envelopes. Each envelope takes the union of its words' positive bits and the intersection of their negative bits. This gives the extra input the most favorable value on each selected row. The largest envelope groups 942 words under packing 400 and uses only negative 48. The audit reconstructs the 45-bit rows and matches them to the checked theorem.

On those 52 positives and negative 48, the theorem forces at least 18 ORs for every monotone fan-in-two circuit satisfying the envelope inequalities. It also supplies a native 18-gate OR chain ignoring the last input, valid for either value of that input on every selected row. Its 19 sources are 0, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24 and 25. Testing the chain against all 468 negatives shows it rejects only row 48. Thus 18 is exact on this projection and exceeds the post-grant budget by one OR. The unrestricted 63-gate problem has no such prefix or projection restriction.

## Reproduction

The exact residual cover DP used four workers, batches of 12, no timeout. Packing search allowed 20,000 nodes per query. All required certificates were found. Projected depth-four search (20 seconds per traversal) and raw replay (120 seconds per job) had zero jobs. The two-negative cover calculations had no deadline. There were no UNKNOWN results.

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1887-complete-188.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1887EnvelopeBound.lean research/statements/PlaneGrant1887EnvelopeBound.txt check
```

Full numerical replay returned 2,831 residual exclusions, one exchange and zero projected jobs. All three regression tests passed.

The checker on pinned Lean 4.36.0 returned **ACCEPTED (check)** for the sharp envelope theorem and re-checked 2,258 constants. The manifest listed one research module and 94 definition modules, all matched to the checked source and upstream commit `12716ce703fb7a1c7e4cc48ab73896a74c33b8a7`. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/12716ce703fb7a1c7e4cc48ab73896a74c33b8a7...seankim96:research/l-meta-2625-grant1887-envelope-bound) contains the proof at `b94b5059883360d8f305749c994fc00bb3a90e54`. The lemma addresses the restricted projection. No upstream desk-unit PR was opened.
