# L-meta-2625 · checkpoint 103 · guarded wire 27

Parent 09ae606d901a57fc5bb443b2acb75313f4dcc778. The desk marks the assignment not_open / set_aside. The public export dated 2026-11-30T15:24:02.482Z lists it as conjectural. No lease issued for this work. Checked 145 prepared fork heads, no open PRs from seankim96, and no outstanding changes on the accepted and merged PRs #7762 and #8170. No new upstream PR: the project intake requires a desk statement or an eligible reduction. The two narrower research lemmas are preserved on separate single-file branches based on 0b6301ab0b47dd7e057f3018eaa1c558b6c6f1c3.

## Exclusion under fixed gate budgets

Case 35, third OR (19,27,1), computing wire 27 OR (wire 19 AND guard wire 32). This frontier assumes exactly 19 guard-reading AND gates, ten ordinary AND gates and at most 19 suffix ORs. The input has 88 independent and 45 dependent products, 133 distinct products and 74 maximal representatives. All 133 were excluded by integer OR-floor certificates on the 52 positive and 468 negative rows. Fourteen pools certify a suffix OR floor of 20 and fifteen certify 21. The exact minimum cover using the 29 recorded pools has size 27. No products remained for the weighted stage. The direct synthesis run uses a wider guard-read constraint, at least 19. CaDiCaL returned UNKNOWN with 59 rows encoded and zero decoded candidates under its 180-second budget. The unrestricted 63-gate question remains open. The cumulative census now covers 1,568 of 2,585 distinct third columns. Resume at (19,30,1), with 33 distinct products and 25 maximal representatives. The next frontier digest appears below.

## Finite row suites

For guarded wire 27, the 133 targets, 46 donor wires and two donor masks give 12,236 comparisons. Their 7,261 distinct mismatch masks reduce to 89 inclusion-minimal masks. The single-wire Lean theorem gives a hitting set of size 40 for those literal masks and proves every hitting set has at least 40 rows. HiGHS attained matching primal and dual bounds of 40 within its 60-second limit. The independent Python replay found 36 mandatory positives, one optimal 37-positive selection and 8,910 ways to complete it with three negative rows.

Across guarded wires 21 through 27 there are 78,292 comparisons and 66 inclusion-minimal masks. Singleton requirements force 49 positives, all except rows 24, 25 and 27. The other 17 constraints require at least three additional tests. The seven-wire Lean theorem proves this minimum of 52 by a compressed residual search and gives a concrete witness with negative rows 92, 225 and 233.

An independent enumeration checked all pairs outside the forced rows and all completions at the minimum size, and a recursive suite count gave the same result. Exactly 550 optimal triples occur and all their rows are negative. Of the 612 optimal pairs for wires 21–26, exactly 110 extend to an optimum for wires 21–27. Each of these 110 pairs can be completed by any of rows 233, 405, 471, 476 and 477, giving exactly the 550 triples. A separate exact profile search shows that just wires (21,27), (22,27) or (23,27) already require 52 tests per pair. The corresponding minima for (24,27), (25,27) and (26,27) are 46, 48 and 46. These pairwise minima, the multiplicities and the product decomposition are numerical replay results. The Lean statements concern minimum test counts for finite masks. Neither statement establishes a bound on unrestricted circuit size.

## Verification

Pinned Lean 4.36.0. The toolchain, checker source, verifier, manifest and definitions in the cached checker checkout agree with the prepared upstream base. Manifest hashes were checked against source files. Each formal verdict below concerns its finite row-suite statement. For direct circuit synthesis, the CaDiCaL wall limit was 180 seconds; a timeout has verdict UNKNOWN.

- Single-wire theorem f2bfdc9bc3356c715ae14fb5cb1c0008aafd8920.
- Seven-wire theorem 2d46f73af75b5634da7090f40204c5ecbedc41cb.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskTwentySevenProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2162 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35SevenWireMinimumTests; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2162 constants
group size, passed: [((2, True), 1), ((4, False), 6), ((4, True), 12)]
group size, passed: [((2, False), 4), ((2, True), 8)]
group size, passed: [((1, True), 8)]
floor histogram [(20, 14), (21, 15)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 133 29 27
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(27,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
targets / wires / comparisons / distinct / minimal 133 46 12236 7261 89
minimum and selected row indices 40 [0, 1, 4, 5, 6, 7, 10, 11, 13, 14, 15, 18, 20, 21, 22, 23, 27, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 64, 71, 233]
forced positives / minimum for pure positive and pure negative clauses 36 37 3
positives / negatives / extendible positive sets / suites 37 3 1 8910
positives / negatives / joint suites 49 3 550
positives / negatives / joint suites 50 2 0
positives / negatives / joint suites 51 1 0
positives / negatives / joint suites 52 0 0
comparisons / minimal masks / mandatory / residual / minimum / optimum triples 78292 66 49 17 52 550
previous pairs / extendible pairs / triples containing a previous pair 612 110 550
all combinations of extendible pairs and third rows work [233, 405, 471, 476, 477]
wire pair / forced rows / additional minimum / total (21, 27) 48 4 52
wire pair / forced rows / additional minimum / total (22, 27) 48 4 52
wire pair / forced rows / additional minimum / total (23, 27) 49 3 52
wire pair / forced rows / additional minimum / total (24, 27) 42 4 46
wire pair / forced rows / additional minimum / total (25, 27) 44 4 48
wire pair / forced rows / additional minimum / total (26, 27) 42 4 46
ranks / sha256 10551 ef762c3ff20333385fac1b42e8a40c1f5a9c87222ceb63d28595981d05754c03
covered / residual / maximal 1568 1017 873
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 221 241
mask / distinct / distinct missing / layouts missing 2 669 173 212
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (19, 30, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2648 331608 0 33 0 33 25 8bf1cb9e3c22ed27036d10466348c17338f7e8fd96541e6a3d3806436afb7f93
survivors with marginal but no common-pool coverage 0
```

## Reproduction

Set CADICAL to the binary bundled with the pinned Lean release. The grouped search uses four workers and bisects groups of four on failure. The weighted stage receives the grouped survivors.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 27 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-27-mask1-postmask-frontier-102.json.gz
h=6ffa5c387fb13c5cc196c570c486e40a8492e429d26bfd6659506d2ba6426e58
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-27-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-103.jsonl.gz" --pair 19 27 --mask 1 >/tmp/disc103
python -u "$p" verify "$f" "$h" "$s-grouped-103.jsonl.gz" --pair 19 27 --mask 1 --output /tmp/left103.gz >/tmp/ver103
h=$(gzip -dc /tmp/left103.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left103.gz "$h" "$s-weighted-103.jsonl.gz" --pair 19 27 --mask 1 >/tmp/wgt103
python -u "$p" verify /tmp/left103.gz "$h" "$s-weighted-103.jsonl.gz" --pair 19 27 --mask 1 --output /tmp/last103.gz >/tmp/end103
if grep -q 'union, maximal 0 0 0 0' /tmp/end103; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-102.json.gz" 1f9a391660cb1a66291e44f0865a008228542a6c8c9b30bcd3fc5b1d5fd40c32 103 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --skip-empty --ledger "$s-grouped-103.jsonl.gz" --ledger "$s-weighted-103.jsonl.gz" >/tmp/all103
fi
python research/order3_case35_masked_certificate_cover.py "$f" 6ffa5c387fb13c5cc196c570c486e40a8492e429d26bfd6659506d2ba6426e58 "$s-grouped-103.jsonl.gz" "$s-weighted-103.jsonl.gz" --case 19 27 1
python research/order3_case35_mask_three_profile_minimum.py --wire 27
python research/order3_case35_four_wire_minimum_tests.py --last 27
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskTwentySevenProfileMinimum.lean research/statements/PlaneCase35MaskTwentySevenProfileMinimum.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35SevenWireMinimumTests.lean research/statements/PlaneCase35SevenWireMinimumTests.txt check

```

Uncompressed SHA-256 values

- case35-h19-19-27-mask1-grouped-103.jsonl.gz — f9d67cf50f68bce92215cff6ef06e7f73df6a0ac2b926badb1541a7a093fc849
- case35-h19-19-27-mask1-weighted-103.jsonl.gz — e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
- case35-h19-19-30-mask1-postmask-frontier-103.json.gz — 8bf1cb9e3c22ed27036d10466348c17338f7e8fd96541e6a3d3806436afb7f93
- case35-h19-postmask-ranks-103.json.gz — ef762c3ff20333385fac1b42e8a40c1f5a9c87222ceb63d28595981d05754c03
