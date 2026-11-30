# L-meta-2625 · checkpoint 93 · wire 15 and the four obsolete optimal suites

Parent research commit 5aa1598e7d1aadd2d62be4f68f3287a4010e5f60. The project export at 2026-11-30T05:17:50.347Z marks 2625 conjectural (j); the targeted desk query returned gap null. The read-only /desk/step query confirmed state not_open, reason set_aside. This is independent research on the fork. No standard lease was obtained, renewed or released. Inspected 125 fork branch heads and the four upstream PRs by seankim96. PRs 7762 and 8170 are merged with acceptance comments and no outstanding review changes. The unrestricted 63-gate lower bound is open.

## Circuit restrictions and certificates

Case 35, third OR wire 15 OR (wire 19 AND guard 32), with the prefix fixed by the SAT command below. Exactly 19 guard-reading ANDs and ten ordinary ANDs, at most 19 suffix ORs. Input table has 52 positive and 468 negative rows. The parent archive's 286 distinct possible sixth ordinary AND products have 113 maximal representatives. Search used four workers, groups of four, recursive bisection and integer certificate replay. Of 49 certificates, 30 force at least 20 ORs and 19 force at least 21. All products are excluded in this model. No weighted objectives were needed. An exact subcover uses 48 of the 49 certificates.

The new rank archive has 10,262 records. At these ranks the next doubly guarded column (15,19,3) has an empty frontier as well. The optional `--skip-empty` mode now checks and incorporates such columns, then saves the next nonempty frontier. Replayed the old columns before this advance. Of 2,585 distinct third columns, 1,535 are covered, with 1,050 still unresolved, 884 maximal. Next case (16,19,2) has 148 distinct products, 83 maximal. The frontier SHA-256 of the decompressed JSON is b43a179b157d25ab90d02a11c7603018142e9c01271d58efff03ed94425d380d.

## Solver outcomes

Two separate physical 63-gate CaDiCaL searches used the pinned Lean 4.36.0 binary, all positive rows, operator counts and shared guard budgets. With minimum 19 guard reads the limit was 180 seconds. With minimum 18 it was 120 seconds, adding negative seeds 146 and 148 (physical rows 198, 200). Both runs ended UNKNOWN. The subset exclusions above come from integer certificate replay.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 15 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 15 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 146 --negative-seed 148 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 18 --seconds 120 --solver "$CADICAL"
```
```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(15,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(15,45) with at least 18 ANDs reading wire 32: UNKNOWN, 61 encoded rows, 0 decoded candidates
```

## Exact test-suite results

For wire 15 alone, the 286 targets and 46 donors in two guard states give 26,312 directed comparisons, 13,014 distinct mismatch masks and 69 inclusion-minimal requirements. The minimum test suite has 46 rows. An explicit suite attains it; 46 pairwise disjoint nonempty mismatch masks also witness the same bound. All 46 disjoint masks are reconstructed by the replay. The Lean theorem checks the exact minimum over the 69 literal requirements. The Python replay checks that these are the minimal physical mismatches. Independent counting by inclusion-exclusion and weighted incidence profiles gives 1,855 suites of type 44 positive and 2 negative, plus 7 of type 45 positive and 1 negative. HiGHS, with a 60-second limit and zero requested optimality gap, returned objective and dual bound 46.

Combining all fourteen guarded-wire frontiers gives 272,964 comparisons; 111 minimal masks, one more than before. The additional mask is supported on 177 negative rows. It occurs for all four missed target columns paired with guard wire 32. Four of the 52 previous minimum suites miss that mask. Each misses exactly eight physical comparisons in wire 15: sorted, zero-based target indices 5, 13, 72 and 96, each paired with raw or guarded wire 32 (these two ports agree). For each obsolete 55-row suite there are exactly two single-row repairs: replace physical row 154 with 198 or 200. Lean verifies this for every possible deletion and insertion over the 111 explicit masks. Replay authenticates those masks and the four suites against the archive.

All 48 surviving optimal suites have 50 positive and 5 negative rows. A 60-second HiGHS run attained 55 on all fourteen branches. A separate 90-second HiGHS run attained 55 on the previous requirements while avoiding the new mask. Exact enumeration independently proves the counts; CaDiCaL recovers the last listed suite when the other 47 are forbidden and returns UNSAT when all 48 are forbidden, allowing 120 seconds per check. Those SAT verdicts refer to size-limited row suites.

## Lean and replay

Pinned official checker, in check mode. The initial disjoint-packing implementation compiled but its verifier process ended with exit 137 and no verdict. The accepted minimum proof forces 43 rows and checks three remaining profiles.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskFifteenProfileMinimum; axioms [Quot.sound, propext, Classical.choice]; kernel re-checked 1730 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35WireFifteenSingleSwap; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1719 constants
```

One-file proof commits based on upstream 75b8a870c47399b984556e96f508fce7a708c8ed: ad85037e557a8f88dd5283daac1574ec3bc38648 (46-row minimum), 792a8b57803bde510ce261fe4e61b33d8f3f69b6 (single-row repairs). Both checker manifests and the identical source files were verified. The pinned toolchain, lakefile and manifest, checker, verifier source, and definitions tree were unchanged between the checker checkout and this upstream base. No upstream submission for this unleased research case.

Run from the research checkout with Python, SciPy and the pinned solver available:

```sh
set -eu
cd /path/to/research-checkout
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-15-19-mask2-postmask-frontier-92.json.gz
h=4f6c0db5495d383db834e17b926a03592e66488983e2f5c6c9b4e04be61e179c
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-15-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-93.jsonl.gz" --pair 15 19 --mask 2 >/tmp/disc93
python -u "$p" verify "$f" "$h" "$s-grouped-93.jsonl.gz" --pair 15 19 --mask 2 --output /tmp/left93.gz >/tmp/ver93
h=$(gzip -dc /tmp/left93.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left93.gz "$h" "$s-weighted-93.jsonl.gz" --pair 15 19 --mask 2 >/tmp/wgt93
python -u "$p" verify /tmp/left93.gz "$h" "$s-weighted-93.jsonl.gz" --pair 15 19 --mask 2 --output /tmp/last93.gz >/tmp/end93
if grep -q 'union, maximal 0 0 0 0' /tmp/end93; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-92.json.gz" e9b2c70af61d98e65758c268c0524200b29980210b28c3d50a84445df90c3abc 93 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --ledger "$s-grouped-93.jsonl.gz" --ledger "$s-weighted-93.jsonl.gz" --skip-empty >/tmp/all93
fi
python research/order3_case35_masked_certificate_cover.py "$f" 4f6c0db5495d383db834e17b926a03592e66488983e2f5c6c9b4e04be61e179c "$s-grouped-93.jsonl.gz" "$s-weighted-93.jsonl.gz" --case 15 19 2
python research/order3_case35_mask_three_profile_minimum.py --wire 15
python research/order3_case35_wire15_optimal_suites.py --solver "$CADICAL"
```

For either proof copy its module and expected statement to the pinned checkout and run `node tools/check-lean.mjs lean/PEqualNP/Research/NAME.lean research/statements/NAME.txt check`.

```text
group size, passed: [((1, True), 1), ((4, False), 14), ((4, True), 14)]
group size, passed: [((2, False), 6), ((2, True), 22)]
group size, passed: [((1, True), 12)]
floor histogram [(20, 30), (21, 19)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 286 49 48
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49]
targets / wires / comparisons / distinct / minimal 286 46 26312 13014 69
minimum and selected row indices 46 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 59]
forced positives / minimum for pure positive and pure negative clauses 43 44 1
positives / negatives / extendible positive sets / suites 44 2 1 1855
positives / negatives / extendible positive sets / suites 45 1 1 7
disjoint physical mismatch masks 46
physical comparisons / distinct masks / minimal / additional negative rows 272964 146256 111 177
forced / additional / exact joint minimum 49 6 55
positives / negatives / joint suites 49 6 0
positives / negatives / joint suites 50 5 48
positives / negatives / joint suites 51 4 0
positives / negatives / joint suites 52 3 0
positives / negatives / joint suites 53 2 0
positives / negatives / joint suites 54 1 0
positives / negatives / joint suites 55 0 0
rows common to all optima / rows in their union 49 65
smallest equivalent branch families [(0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15)]
previous / retained / lost 52 48 4
lost extension / physical misses (sorted target, donor, guarded) / single swaps [25, 60, 154, 295, 397, 488] [(5, 32, 0), (5, 32, 1), (13, 32, 0), (13, 32, 1), (72, 32, 0), (72, 32, 1), (96, 32, 0), (96, 32, 1)] 2
lost extension / physical misses (sorted target, donor, guarded) / single swaps [25, 60, 154, 295, 456, 473] [(5, 32, 0), (5, 32, 1), (13, 32, 0), (13, 32, 1), (72, 32, 0), (72, 32, 1), (96, 32, 0), (96, 32, 1)] 2
lost extension / physical misses (sorted target, donor, guarded) / single swaps [27, 60, 154, 295, 397, 488] [(5, 32, 0), (5, 32, 1), (13, 32, 0), (13, 32, 1), (72, 32, 0), (72, 32, 1), (96, 32, 0), (96, 32, 1)] 2
lost extension / physical misses (sorted target, donor, guarded) / single swaps [27, 60, 154, 295, 456, 473] [(5, 32, 0), (5, 32, 1), (13, 32, 0), (13, 32, 1), (72, 32, 0), (72, 32, 1), (96, 32, 0), (96, 32, 1)] 2
all but last blocked SAT, expected suite recovered
all blocked UNSAT
case35-h19-15-19-mask2-grouped-93.jsonl.gz [(20, 30), (21, 19)]
case35-h19-15-19-mask2-weighted-93.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (19, 36, 1) 2646 331099 0 0 0
fresh (14, 19, 3) 2649 329697 0 0 0
fresh (16, 19, 3) 2649 329697 0 0 0
fresh (18, 19, 3) 2649 329697 0 0 0
fresh (19, 23, 3) 2649 329700 0 0 0
fresh (19, 42, 1) 2647 331358 0 0 0
fresh (19, 43, 1) 2646 331154 0 0 0
fresh (19, 44, 1) 2710 341629 0 0 0
fresh (36, 42, 0) 2648 331993 0 0 0
fresh (36, 43, 0) 2647 331849 0 0 0
fresh (36, 44, 0) 2648 331902 0 0 0
fresh (42, 43, 0) 2649 332204 0 0 0
fresh (43, 44, 0) 2650 332232 0 0 0
fresh (0, 19, 2) 2704 340472 0 0 0
fresh (1, 19, 2) 2703 340336 0 0 0
fresh (2, 19, 2) 2649 329697 0 0 0
fresh (3, 19, 2) 2706 340909 0 0 0
fresh (4, 19, 2) 2713 342337 0 0 0
fresh (5, 19, 2) 2713 342337 0 0 0
fresh (6, 19, 2) 2648 329538 0 0 0
fresh (8, 19, 2) 2713 342344 0 0 0
fresh (9, 19, 2) 2704 340538 0 0 0
fresh (10, 19, 2) 2713 342344 0 0 0
fresh (11, 19, 2) 2713 342344 0 0 0
fresh (13, 19, 2) 2711 341878 0 0 0
fresh (14, 19, 2) 2713 342344 0 0 0
fresh (15, 19, 2) 2709 341493 0 0 0
ranks / sha256 10262 e649f2eb224394f4eef9b10b040b1975386dfec6dfa179735727005a5c14a49c
covered / residual / maximal 1532 1053 885
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 199 238
mask / distinct / distinct missing / layouts missing 3 531 27 46
double-masked maximal representatives 23
next / down-set (15, 19, 3) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2648 329548 0 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
closed empty third column (15, 19, 3)
covered / residual / maximal 1535 1050 884
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 230 250
mask / distinct / distinct missing / layouts missing 2 669 197 236
mask / distinct / distinct missing / layouts missing 3 531 24 40
double-masked maximal representatives 22
next / down-set (16, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342344 22 148 19 148 83 b43a179b157d25ab90d02a11c7603018142e9c01271d58efff03ed94425d380d
survivors with marginal but no common-pool coverage 0
```
