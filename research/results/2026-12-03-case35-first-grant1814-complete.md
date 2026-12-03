# Case 35, first OR 1814 and a general OR lower bound

Assignment L-meta-2625 remained conjectural in the [14:26 UTC project map](https://data.pequalnp.com/data/map/overview.4fd432064d04.json) on 3 December 2026. The desk returned `not_open / set_aside`. This session took no lease. No other lease was changed. At entry seankim96 had 224 fork branches and zero open upstream PRs. Both #7762 and #8170 were merged, each with accepted intake and no outstanding review request. The preceding cumulative commit is `b4e6e57ce037a853167dd41e80f781e385b1acc0`.

## A packing criterion for arbitrary width and OR budget

Let P be positive input masks, N a nonempty list of negative masks, and k any natural number. A packing of size m for a list of negatives consists of m positives such that for every distinct pair, some listed negative contains every bit common to the pair. An input conjunction false on all the listed negatives can therefore cover at most one packed positive.

Suppose each negative individually admits a packing of size k, and their union (the list N itself) admits one of size k+1. Every native monotone fan-in-at-most-two circuit separating P from N must contain at least k OR gates. The number of AND gates, input width, choice of output wire and number of pivots are unrestricted. Singleton packings may select different positives.

The argument expands the output through the sequence of OR gates, retaining input conjunctions. At a single pivot, at most one new term is needed per OR that is false there. With fewer than k ORs, every OR must be false on every pivot to cover k individually packed positives. The same expansion now works on all pivots together with at most k terms, contradicting the joint packing of size k+1.

## Application to first choice 1814

The 17-gate prefix exposes 43 wires. There are 19 guard reads in total and 46 suffix gates comprising 17 guard-reading ANDs, 10 other ANDs and 19 ORs. The numerical relaxation allows unlimited AND gates and wire sharing. On all 52 positives and 468 negatives, first choice 1814 is wire 10 OR wire 13. After that grant 22 negative rows still have singleton cover number 18, ruling out an AND-only continuation. The bank has 2,976 maximal second OR choices, each leaving 17 ORs.

* For **2,954** choices, canonical-term and direct-mask exact cover computations agreed on a simultaneous minimum exceeding 18 on the tight rows. Four workers, twelve choices per batch, no deadline. Every one of these choices also has an explicit packing certificate at k=18 on the actual 45-wire bank. The certificates use two pivots for 2,604 choices, three for 332, and four for 18. These are witness sizes; minimality of the pivot count was not required. The search allowed 20,000 nodes per clique query. Each returned witness was checked separately against the reconstructed 45-bit masks.
* **6** further choices equal previously excluded first words on all 520 rows. Since the original OR 1814 only reads the prefix, it can be constructed immediately after the donor. Swapping the two added wire indices transfers the donor exclusion. The six rank correspondences are in the ledger.
* **16** further choices were checked on all 52 positives and the 48 negatives with greatest singleton cost, ties broken by index. The primary traversal and replay agreed on every frontier and reached zero within three levels. The maximum depth was four, with five workers and 850 MiB each. The timer allowed 20 seconds each for primary traversal and replay, after selecting rows. Initial cover maxima exceeded four. In particular rank 623 produced 2555, 256, 0.

Numerical verdict for the case with first OR 1814 is **EXCLUDED**. There remain 164 first representatives in case 35, starting with 1851. Unrestricted 63-gate existence remains open.

## Reproduce

From the cumulative branch root:

```sh
l=research/results/case35-grant1814-complete-174.json.gz
a=research/order3_case35_grant1599_completion.py
python "$a" --checkpoint "$l" --recompute
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlanePivotPackingOrBound.lean research/statements/PlanePivotPackingOrBound.txt check
python "$a" --checkpoint "$l" --emit-instance 242 > /tmp/Pivot242.lean
(cd lean && lake build PEqualNP.Research.PlanePivotPackingOrBound && lake env lean /tmp/Pivot242.lean)
```

The ledger stores all second-rank records, the parent and bank hashes, the three kinds of exclusion, the packing witnesses and the remaining first indices. The emitted theorem for second rank 242 uses negative rows 46, 198, 200 and 251. Lean elaborated and checked this concrete application as well as the general theorem. The other 2,953 packing instances were validated by Python; an individual Lean proof can be emitted for any of them. Three regression tests passed.

An additional unfactorized replay disabled the residual-row optimization. With two workers, 850 MiB per worker and 45 seconds per rank it confirmed 15 frontiers and returned UNKNOWN for 623 (the driver coalesces timeout and memory exhaustion). Retrying only 623 with one worker, 120 seconds and no explicit per-worker memory cap reproduced 2555, 256, 0. Both outcomes are retained; the UNKNOWN supplied no exclusion.

On pinned Lean 4.36.0 the repository checker returned **ACCEPTED (check)** against the research statement. It kernel-rechecked 2,185 constants, using propext, Quot.sound and Classical.choice. All 94 definition hashes matched upstream `67e9f861ddac6e38935180159db82819cea159fd`. The research-module hash matched the published file. The proof branch adds one file, commit `f270056fe58ac842f4747b04376024549f5a5033`. The desk has set the unit aside and this theorem supplies a certificate criterion; no upstream unit PR was opened. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/67e9f861ddac6e38935180159db82819cea159fd...seankim96:research/l-meta-2625-pivot-packing-or-bound).
