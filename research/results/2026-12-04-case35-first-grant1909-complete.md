# L-meta-2625 · Case 35 · First OR 1909 and a two-grant packing screen

The incoming research checkpoint was `dc5fc2f03fd23df0b39792d594ca8c9e8a90c4d9`. Of the 144 remaining first OR choices in this fixed branch, **117 are newly excluded by numerical replay**. The frontier now has **27 first ranks and 92 unresolved ordered pairs**, or 46 distinct continuation jobs after checking for swapped inputs. The unrestricted question about a 63-gate circuit remains open.

## Exact 18-OR projection

First grant 1909 is `w14 OR (w11 AND w23)` on the original 43-wire bank. Use the fixed 17-gate prefix, exactly 19 physical guard reads, and a 46-gate suffix with 17 guard-reading ANDs, ten ordinary ANDs and 19 ORs. The relaxation allows free conjunctions and sharing. After charging two ORs the continuation has 17 ORs left. The test bank has 52 positives and 468 negatives.

For 2,904 of 2,905 second grants after 1909, the exact minimum joint clean cover is between 26 and 45 terms where at most 18 are possible. Every one of these exclusions has a packing certificate. Second rank 410 equals previously excluded first rank 1584 on all 520 rows. Both first grants are constructible on the original bank, so swapping them eliminates the final continuation.

The 2,904 certificates reduce to 31 shared packings and 325 signed envelopes. The largest envelope covers 954 second ranks with the single negative pivot 46. The Lean theorem proves that any separating monotone fan-in-two circuit on that projection needs at least 18 ORs, even with an admissible auxiliary bit. It also constructs a circuit using exactly 18 ORs that works for either auxiliary bit on all 52 positives and on pivot 46. Evaluating that circuit against the full bank rejects only negative 46 and accepts the other 467 negatives.

Pinned Lean 4.36.0 and the repository checker returned **ACCEPTED (check)** on the exact lower-and-upper statement. The kernel re-checked 2,258 constants. Source hashes matched all 94 upstream definition modules and the contribution file against upstream `7584f2242d2e60bb40c268175052a4f58e566abd`. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/7584f2242d2e60bb40c268175052a4f58e566abd...seankim96:research/l-meta-2625-grant1909-envelope-bound) points to fork commit `8fea96d27f63fea14ff3e47b8c4f9708d5b8b082`.

## Applying the certificates directly on both grant columns

For each of the 2,259 stored original-bank certificates, consider one pair of packed positives. Every originally eligible pivot contains all original coordinates common to the pair. If both positives accept the first grant, discard the eligible pivots where that grant is false. Apply exactly the same condition to the second grant. At least one *common* eligible pivot must survive both filters. Apply this test to every pair in each individual packing and each joint packing. Success preserves the 18-OR packing lower bound.

The implementation uses bitsets indexed by candidate second grants. A separate calculation verifies every accepted pair by encoding pairs of positives instead. At each pivot it unions the pairs hit by a coordinate false there, over all 45 coordinates. No such pair can belong to its own individual packing. A joint pair must escape this union at some pivot.

| Stage on the incoming 144 first ranks | Result |
| --- | --- |
| Ordered maximal grant pairs | 424,604 |
| Exclusions by fixed packing certificates | 418,824 |
| Exact residual cover checks on the other 5,780 | 5,126 additional exclusions |
| After known first-rank exchanges and exhaustion of 1909 | 353 ordered pairs on 68 first ranks |
| Distinct projected searches after grouping reciprocal pairs | 181 |
| Projected searches confirmed by both factored and raw replay | 135 |
| Timeouts, retained as UNKNOWN | 33 during projected search/replay and 13 during raw replay |
| Other frontiers still open at depth four | 0 |
| Final frontier | 27 first ranks, 92 ordered pairs, 46 distinct jobs |

The prior two screens together covered 314,947 pairs on the same 144 ranks. The direct packing test therefore excludes at least 103,877 pairs beyond that union. Each swap uses either an already excluded first rank or one closed in a strictly earlier round. Reciprocal ordered pairs share a continuation only after comparing both complete 520-bit grant words. A projected timeout leaves that search UNKNOWN even if another independent argument closes its first rank.

## Budgets and replay

The original packing discovery allowed 20,000 nodes per graph. The direct packing and exact-cover replay ran on four workers without a time limit. Each projected job used all 52 positives, 48 negative rows selected by exact one-pivot cost, a four-step exploration cap and an 850 MiB per-process memory limit. The first two jobs (2357/417 and 2501/447) used 20 seconds per factored traversal and 120 seconds for raw replay. The other 179 jobs used 5 seconds per factored traversal and 12 seconds for raw replay. Full audit allows at least 20/120 seconds to replay the confirmed exclusions. Certificate acceptance and clean-cover comparisons are finite numerical checks. The Lean checker verdict applies specifically to the exact 18-OR projection.

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1909-complete-195.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1909EnvelopeBound.lean research/statements/PlaneGrant1909EnvelopeBound.txt check
```

Full replay regenerated the packing screen and residual covers on all 144 incoming first ranks, reproduced all 135 confirmed projected exclusions with raw replay, and reconstructed the same remaining frontier. All five regression tests passed, including checks for circular exchanges and raw timeouts.

The compressed checkpoint stores the unresolved jobs in `two_grant_packing.unfinished`, all per-job results and budgets in `two_grant_packing.projections`, and every first-rank cover and exchange in `two_grant_packing.records`. The first job is first rank 1911 with second rank 510. Its reciprocal is first rank 1992 with second rank 464. Both orientations have the same continuation after swapping the two input wires. For a targeted retry, pass either the saved two-member group or a single ordering to `check_projection` in `research/order3_case35_two_grant_packing.py`. Supply the original bank from `parent_pool()`, the integer words decoded from `parent_archive`, and explicit factored and raw time budgets. Retain the original UNKNOWN in the history.

The desk listed the exact unit as a conjecture with three live reductions and returned no lease on the exact request. No beat or release was due. At session start there were 245 fork branches, no open upstream PRs by seankim96 and no actionable requests on merged PRs [7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [8170](https://github.com/open-goat/pequalnp-proofs/pull/8170). The exact-unit statement asks for a 63-gate witness. The projection theorem is preserved on the fork as a one-file contribution. No new upstream PR was opened.
