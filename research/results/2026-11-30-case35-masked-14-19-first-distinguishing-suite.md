# L-meta-2625 · checkpoint 92 · the first distinguishing suite

Parent research commit 21170a4be49a1a929ad8e65ecab63a72fe80d501. Project export 2026-11-30T04:26:16.493Z: node 2625 has status j (conjectural). Reviewed the 123 fork branch heads, including the two prepared at checkpoint 91, and four authored upstream PRs. #7762 and #8170 are merged with acceptance comments and no outstanding change requests. The desk returned gap null for this unit. No lease acquired, renewed, or released. These independent research proofs are preserved on one-file fork branches. The unrestricted 63-gate question remains open.

## Restricted circuit exclusion

Fix case 35 and third OR column 14 OR (19 AND 32), reading numbers as wire IDs. The restricted model uses exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 remaining ORs. Start from the authenticated 167 sixth ordinary AND candidates with 88 maximal representatives. Replay on 52 positive and 468 negative boundary inputs. Four workers used groups of four, bisecting failed groups. Forty-six basic certificates gave OR floors 20 (25 records) and 21 (21 records). Three products remained, with two maximal representatives. Weighted packing, with 12 seconds per MILP objective, produced two further floor-20 certificates. Exact integer replay eliminates all three. An exact minimum cover selected 47 of the 48 available certificates. This exclusion applies under the stated restrictions.

```text
group size, passed: [((4, False), 16), ((4, True), 6)]
group size, passed: [((2, False), 10), ((2, True), 22)]
group size, passed: [((1, False), 2), ((1, True), 18)]
floor histogram [(20, 25), (21, 21)]
independent, dependent, union, maximal 3 2 3 2 0edb14276084391f5135af0eff313bc66918762f53a83e55235f7a59c94992de
0x1100440000010008c006043000001040000010024900040a00002410000000000000000000000a00000006068058000001a00000b300000000690000003100030 MILP statuses [(129, -8, 0), (129, 0, 0), (129, 4, 0), (97, -14, 0)] floor 20
0x1100440000010008c006043000001051030054064903854a003424140c0002c01600021000028a1c0001a606805800d841a005a2b300000688690000003500030 MILP statuses [(129, -8, 0)] floor 20
floor histogram [(20, 2)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 167 48 47
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
```

The separate physical 63-gate run used pinned CaDiCaL with a 180-second limit, all positive rows, five seeded negatives, operator and shared guard bounds, and at least 19 guard reads.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 14 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
```
```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(14,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
```

A second physical search relaxed the guard-read minimum from 19 to 18 and seeded its six negatives from the distinguishing witness below. Its separate limit was 120 seconds.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 14 45 --all-positives --negative-seed 2 --negative-seed 36 --negative-seed 223 --negative-seed 352 --negative-seed 432 --negative-seed 453 --operator-bounds --shared-guard-budget --min-guard-reads 18 --seconds 120 --solver "$CADICAL"
```
```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(14,45) with at least 18 ANDs reading wire 32: UNKNOWN, 60 encoded rows, 0 decoded candidates
```

## What the thirteenth frontier changes

Compare the new frontier with the twelve in checkpoint 91. Each mismatch mask is a set of rows on which a donor loses a required positive or introduces a forbidden negative. A test suite rejects every proposed substitution precisely when it hits every mask. After 246,652 candidate/donor comparisons, there are 134,126 distinct masks. The old 109 inclusion-minimal masks all remain; the only addition is a mask of 131 rows (positive indices 24 and 25, and 129 negative indices). Six new physical comparisons supply exactly this requirement. All use unmasked donor 26.

**Sharp threshold.** Every old covering suite of size at most 55 also covers the new requirement. Size 56 is the first at which a previously covering suite can miss it. The checker theorem supplies an explicit such suite of 56 and a universal lower bound of 56 for every such suite over the old literal masks. The archive replay equates these literals with the old physical comparisons and the forbidden mask with the single additional requirement. The proof projects the 109 constraints onto the complement of the new mask, leaving 100 inclusion-minimal masks. The projected system forces every one of its 50 available positives. A kernel-checked search on 49 covering profiles proves at least six further rows are needed. An initial list-based search compiled but the verifier exited 137 without a verdict. The accepted proof tracks the remaining constraints in a 25-bit integer and checks the same statement. The 56-row witness attains both requirements.

The known optimum on the twelve branches was 55. All 52 old optimum suites still work, so the thirteen-frontier optimum and its full set of minimizers are unchanged. At size 56 exact enumeration finds 925,976 suites which distinguish the frontiers, all using 50 positives and six negatives. The threshold is a Lean theorem. The count was computed both by partitioning on physical row indices and, independently, by compressing interchangeable rows and weighting profile choices by their multiplicities. At minimum size no two interchangeable rows can both occur. A 90-second-limit HiGHS search found the 56-row witness and returned objective and dual bound 56. The original, unrestricted-by-obstacle joint HiGHS search used a 60-second limit and reached 55. For the new frontier by itself, a distinct 60-second-limit search reached 49; its exact minimum and witness are also kernel checked. Integer counting gives 5,417 optimal single-frontier suites, all using 47 positive and two negative rows.

```text
comparisons / previous / current / projected minimal masks 246652 109 110 100
single new requirement: positive and negative row counts 2 129
new requirement supplied by (target, donor, mask) [(4, 26, 0), (9, 26, 0), (33, 26, 0), (147, 26, 0), (148, 26, 0), (156, 26, 0)]
retained minimum suites 52
positives / negatives / joint suites 50 6 925976
positives / negatives / joint suites 51 5 0
positives / negatives / joint suites 52 4 0
positives / negatives / joint suites 53 3 0
positives / negatives / joint suites 54 2 0
positives / negatives / joint suites 55 1 0
positives / negatives / joint suites 56 0 0
size-56 suites excluded 925976
targets / wires / comparisons / distinct / minimal 167 46 15364 9100 73
minimum and selected row indices 49 [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 72, 100]
forced positives / minimum for pure positive and pure negative clauses 45 47 0
positives / negatives / extendible positive sets / suites 47 2 4 5417
positives / negatives / extendible positive sets / suites 48 1 0 0
positives / negatives / extendible positive sets / suites 49 0 0 0
```

## Checker, artifacts and replay

Pinned Lean 4.36.0 in official check mode. The checker, verifier, toolchain and definition sources in the local checker checkout match upstream be931ff99bc77fe1a99bb7a2f6a2e3f474f87fcf. Both one-file proofs passed the plain-source and import screens. Replayed each manifest against all 87 definition files and the theorem source.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskFourteenProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35FirstDistinguishingSuite; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1731 constants
```

[Single-frontier test minimum](https://github.com/seankim96/pequalnp-proofs/commit/a2cab6a498a7659eeee14c1497d92b55012ea6d1) · [First distinguishing suite](https://github.com/seankim96/pequalnp-proofs/commit/9afa59ece3876befa4d52e9da2e5bf22aa72d1ad).

From the research checkout, with CADICAL pointing to the pinned executable:

```sh
python research/order3_case35_mask_three_profile_minimum.py --wire 14
python research/order3_case35_distinguishing_suite.py
set -eu
# research checkout root
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-14-19-mask2-postmask-frontier-91.json.gz
h=5556b60d0fabc6430b8e647afdc6d1c4c98e4ef3c64ef490807ab3df484a517e
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-14-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-92.jsonl.gz" --pair 14 19 --mask 2 >/tmp/disc92
python -u "$p" verify "$f" "$h" "$s-grouped-92.jsonl.gz" --pair 14 19 --mask 2 --output /tmp/left92.gz >/tmp/ver92
h=$(gzip -dc /tmp/left92.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left92.gz "$h" "$s-weighted-92.jsonl.gz" --pair 14 19 --mask 2 >/tmp/wgt92
python -u "$p" verify /tmp/left92.gz "$h" "$s-weighted-92.jsonl.gz" --pair 14 19 --mask 2 --output /tmp/last92.gz >/tmp/end92
if grep -q 'union, maximal 0 0 0 0' /tmp/end92; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-91.json.gz" 1928298465339201035c1161229b14ff254ec1f8a115ec7be67eeb15e6f3ade4 92 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --ledger "$s-grouped-92.jsonl.gz" --ledger "$s-weighted-92.jsonl.gz" >/tmp/all92
fi

```

Copy each proof and expected statement into the checker checkout and run:

```sh
for name in PlaneCase35MaskFourteenProfileMinimum PlaneCase35FirstDistinguishingSuite; do
  node tools/check-lean.mjs "lean/PEqualNP/Research/$name.lean" "research/statements/$name.txt" check || exit 1
done
```

Next frontier:

```text
next / down-set (15, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2709 341493 75 286 69 286 113 4f6c0db5495d383db834e17b926a03592e66488983e2f5c6c9b4e04be61e179c
survivors with marginal but no common-pool coverage 0
```
