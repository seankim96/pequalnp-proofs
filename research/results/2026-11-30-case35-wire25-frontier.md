# L-meta-2625 · checkpoint 101 · guarded wire 25

Parent 5a6f9c876c3da435c28c80cbf7dc5f12c266e772. The desk marks the assignment not_open / set_aside. The public export dated 2026-11-30T13:15:42.965Z lists it as conjectural. No lease issued for this work. Checked 141 prepared fork heads, no open PRs from seankim96, and no outstanding changes on the accepted and merged PRs #7762 and #8170. No new upstream PR: the project intake requires a desk statement or an eligible reduction. The two narrower research lemmas are preserved on separate single-file branches based on 1db76047929be0078b7c8d634429b2058ed67f8e.

## Exclusion under fixed gate budgets

Case 35, third OR (19,25,1), computing wire 25 OR (wire 19 AND guard wire 32). Exactly 19 guard-reading AND gates, ten ordinary AND gates and at most 19 suffix ORs. The input frontier had 223 independent products, 14 dependent products, 223 distinct and 86 maximal. The grouped and weighted stages replay integer OR-floor certificates on the 52 positive and 468 negative rows. All 223 products were excluded by a floor exceeding 19. Of the 43 certificate pools, 24 have OR floor 20 and 19 have floor 21. Exact cover replay found a minimum subcover of 41. The census also closes the doubly guarded column (19,25,3) with zero survivors. Continue with (19,26,1): 83 distinct products, 57 maximal. Include both (19,25,1) and (19,25,3) among closed cases in the next census. The frontier replay and direct synthesis logs below have independent verdicts. The unrestricted 63-gate question remains open.

## Finite row suites

Wire 25 gives 20,516 target/donor comparisons, 10,404 distinct mismatch masks and 57 inclusion-minimal masks. HiGHS under a 60-second budget found matching primal and dual objectives of 41. An independent disjoint packing of 41 masks gives the same lower bound. The Lean theorem proves the exact minimum of 41 for the literal minimal masks. Two exact counts in Python give just four optimal suites. Each consists of the 39 forced positive rows, positive row 24, and exactly one of negative rows 59, 70, 172, 176 (zero-based combined table indices).

Across wires 21 through 25, the 58,420 comparisons reduce to 52 inclusion-minimal masks. Forty-nine specified positive rows are mandatory, all positives except 24, 25 and 27. Three remaining masks have sizes 69, 81 and 177. Their common intersection has exactly 22 rows, all negative. The second Lean theorem proves the exact minimum of 50 and classifies every optimum as those 49 positives plus one of the 22 listed negatives. This removes 32 of the 54 choices from checkpoint 100. The replay reconstructs the masks from the five authenticated frontier archives.

## Verification

Pinned Lean 4.36.0. The toolchain, checker source, verifier, manifest and definitions in the cached checker checkout agree with the prepared upstream base. Manifest hashes were checked against source files. Each formal verdict below concerns its finite row-suite statement. For direct circuit synthesis, the CaDiCaL wall limit was 180 seconds; a timeout has verdict UNKNOWN.

- Single-wire theorem 10f2cc950f2dc4438140a7d1685ea5f7e7f49b19.
- Five-wire theorem 46105b1a09efc48887c4a3eaaa8755c388cead58.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskTwentyFiveProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2162 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35FiveWireMinimumTests; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2155 constants
group size, passed: [((2, False), 1), ((4, False), 14), ((4, True), 7)]
group size, passed: [((1, True), 2), ((2, False), 6), ((2, True), 22)]
group size, passed: [((1, True), 12)]
floor histogram [(20, 24), (21, 19)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 223 43 41
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(25,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
targets / wires / comparisons / distinct / minimal 223 46 20516 10404 57
minimum and selected row indices 41 [1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 59]
forced positives / minimum for pure positive and pure negative clauses 39 40 1
positives / negatives / extendible positive sets / suites 40 1 1 4
additional positive / eligible negative rows 24 [59, 70, 172, 176]
physical comparisons / minimal masks / mandatory rows / residual masks / optimal extensions 58420 52 49 3 22
ranks / sha256 10507 08f3a81a41aaa594c12d008c1a388aea294057030d0d82ef42f400ea9caafd79
covered / residual / maximal 1559 1026 876
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 224 244
mask / distinct / distinct missing / layouts missing 2 669 179 218
mask / distinct / distinct missing / layouts missing 3 531 24 40
double-masked maximal representatives 22
next / down-set (19, 25, 3) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2649 329700 0 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
closed empty third column (19, 25, 3)
covered / residual / maximal 1562 1023 875
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 223 243
mask / distinct / distinct missing / layouts missing 2 669 177 216
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (19, 26, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2699 339407 48 72 11 83 57 68a3716b627b0eae7713b966d5d741549ce4e9336e3fd920039f29bca17475e1
survivors with marginal but no common-pool coverage 0
```

## Reproduction

Set CADICAL to the binary bundled with the pinned Lean release. The grouped search uses four workers and bisects groups of four on failure. The weighted stage receives the grouped survivors.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 25 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-25-mask1-postmask-frontier-100.json.gz
h=a957f5d7994228b0370f5b867bb17b223ffaa38e53ae6eba15f0dca99288ddd7
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-25-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-101.jsonl.gz" --pair 19 25 --mask 1 >/tmp/disc101
python -u "$p" verify "$f" "$h" "$s-grouped-101.jsonl.gz" --pair 19 25 --mask 1 --output /tmp/left101.gz >/tmp/ver101
h=$(gzip -dc /tmp/left101.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left101.gz "$h" "$s-weighted-101.jsonl.gz" --pair 19 25 --mask 1 >/tmp/wgt101
python -u "$p" verify /tmp/left101.gz "$h" "$s-weighted-101.jsonl.gz" --pair 19 25 --mask 1 --output /tmp/last101.gz >/tmp/end101
if grep -q 'union, maximal 0 0 0 0' /tmp/end101; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-100.json.gz" b911cabe9f86409ba806fefa968be8fbfd2e478e62de313059ed3a59d4b98a76 101 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --skip-empty --ledger "$s-grouped-101.jsonl.gz" --ledger "$s-weighted-101.jsonl.gz" >/tmp/all101
fi
python research/order3_case35_mask_three_profile_minimum.py --wire 25
python research/order3_case35_four_wire_minimum_tests.py --last 25
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskTwentyFiveProfileMinimum.lean research/statements/PlaneCase35MaskTwentyFiveProfileMinimum.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35FiveWireMinimumTests.lean research/statements/PlaneCase35FiveWireMinimumTests.txt check

```

Uncompressed SHA-256 values

- case35-h19-19-25-mask1-grouped-101.jsonl.gz — 48dc2f40b075dd68bbf5afe902885d5c2e65a6cbb6e5a92a5ac4548b8b982dc6
- case35-h19-19-25-mask1-weighted-101.jsonl.gz — e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
- case35-h19-19-25-mask3-postmask-frontier-101.json.gz — ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
- case35-h19-19-26-mask1-postmask-frontier-101.json.gz — 68a3716b627b0eae7713b966d5d741549ce4e9336e3fd920039f29bca17475e1
- case35-h19-postmask-ranks-101.json.gz — 08f3a81a41aaa594c12d008c1a388aea294057030d0d82ef42f400ea9caafd79
