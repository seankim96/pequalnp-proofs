# L-meta-2625 · checkpoint 90 · 52 optimal test suites across eleven branches

Parent research commit 9edcda2e47b52d5307b915aec1018f89c9eb630c. At 2026-11-30T02:25:37.545Z the public program labelled node 2625 conjectural. The desk returned gap null (not open to this session). No lease was acquired, renewed or released. Reviewed 119 fork branch heads and four authored upstream PRs. Both #7762 and #8170 were merged with checker acceptance and no actionable comments. The unrestricted 63-gate question remains open.

## Positive and negative test requirements

Use the archived case-35 frontiers for the third OR column wire i OR (wire 19 AND wire 32), for i in 0,1,2,3,4,5,6,8,9,10,11. Compare each candidate sixth ordinary AND to each available donor wire, raw and guard-masked. A comparison is detected when the donor loses a required positive or introduces a forbidden negative. The replay authenticates each source archive, reconstructs 213,440 comparisons, deduplicates their 115,702 different masks, and checks the 105 inclusion-minimal masks against the Lean statement.

**Lean result.** Every common suite for these 105 masks must include at least 46 of the 52 positive rows and at least five of the 468 negative rows. An explicit suite attains the total of 51, so each bound is sharp simultaneously. Forty-five positive rows are forced by singleton masks. A further positive constraint requires one of rows 24, 25, 27. For the separate negative bound, the proof maps the negative rows of any covering suite to profiles on 14 entirely negative masks. The kernel verifies that four of the 21 profiles cannot cover those masks. The first 25-mask, 73-profile proof compiled but its checker process exited 137 before delivering a verdict. The replacement uses fewer constraints and the identical theorem statement. This lower bound on negative rows applies even when all 52 positive rows are available.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35ElevenBranchTestBalance; axioms [Quot.sound, propext, Classical.choice]; kernel re-checked 1736 constants
```

[One-file Lean balance proof](https://github.com/seankim96/pequalnp-proofs/commit/5be6e36869e116b1f2735505b068ff030080f2a9).

**Computational characterization.** There are exactly 52 different suites of size 51. Holding the ten other frontiers fixed, adding wire 11 cuts the number of optimal suites from 2,636 to 52, eliminating 2,584 choices while retaining the same minimum. Removing wire 0 alone leaves 52 suites, while removing wire 1 alone leaves 7,091. Each deletion preserves the four-branch witness for the lower bound of 51. All 52 current extensions are in the archive: append any listed six indices to the 45 forced indices in the joint certificate. Sixteen extensions use positive row 24, eighteen use 25, and eighteen use 27. The intersection of the full suites consists of the 45 forced positives; the union has 62 rows. Exhaustiveness comes from an independent count over optional positives and a recurrence that partitions negative completions by their first selected row in a missed mask. The archive verifier checks the size and coverage of each distinct suite against every minimal mask and checks the count. An independent CNF used one variable per row, a sequential cap of six unforced rows, and one blocking clause per listed suite. With 51 suites blocked, pinned CaDiCaL returned the remaining listed suite. With all 52 blocked it returned UNSAT (120-second cap per call). This UNSAT verdict concerns the existence of an unlisted test suite, not the physical circuit.

Two meanings of retaining the original test problem lead to different numbers of branches:

* Four branches (3,8,9,10) already force size 51. For each of the 165 triples of branches the certificate supplies a suite of size at most 50. A binary HiGHS search used six seconds per group and three seconds per trial core deletion to find these witnesses. Exact replay verifies them.
* To retain **all covering suites of every size**, the unique smallest branch set consists of the ten wires other than wire 2. A branch family is equivalent precisely when it contains all 105 inclusion-minimal masks. If it omits one, its complement in the 520-row universe hits every remaining requirement, since no other mask is a subset of that minimal mask. Enumeration of the branch subsets verifies uniqueness. This redundancy refers to the donor tests.

```text
branches / comparisons / distinct / minimal 11 213440 115702 105
forced / additional / exact joint minimum 45 6 51
positives / negatives / joint suites 45 6 0
positives / negatives / joint suites 46 5 52
positives / negatives / joint suites 47 4 0
positives / negatives / joint suites 48 3 0
positives / negatives / joint suites 49 2 0
positives / negatives / joint suites 50 1 0
positives / negatives / joint suites 51 0 0
rows common to all optima / rows in their union 45 62
smallest equivalent branch families [(0, 1, 3, 4, 5, 6, 8, 9, 10, 11)]
all but last blocked SAT, expected suite recovered
all blocked UNSAT
forced / additional / exact joint minimum 45 6 51
least branches retaining joint minimum / witness 4 [3, 8, 9, 10]
```

## Sixth-AND exclusion under the wire-11 prefix

Fix the physical prefix in the SAT commands below, exactly 19 guard-reading ANDs, ten ordinary ANDs and a suffix OR budget of 19. The parent archive contains 198 independent and 70 dependent products, 251 distinct products and 117 maximal products. Use all 52 positive and 468 negative boundary inputs. Four workers searched groups of four and bisected the failures. Replaying 53 integer certificates yields 29 OR floors of 20 and 24 floors of 21. This excludes every product in the restricted case. An exact minimum subset of this ledger covering all 251 products has size 50. The weighted fallback (12 seconds per objective) had no remaining products.

```text
group size, passed: [((1, True), 1), ((4, False), 18), ((4, True), 11)]
group size, passed: [((2, False), 5), ((2, True), 31)]
group size, passed: [((1, True), 10)]
floor histogram [(20, 29), (21, 24)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 251 53 50
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53]
```

For this branch alone the 23,092 donor comparisons reduce to 86 inclusion-minimal masks. The Lean theorem gives a 44-row witness and proves no smaller suite suffices, using 38 forced rows and six further rows for 11 residual requirements on nine profiles. The independent exact computation reports 195 minimum suites. Each consists of 42 positive and two negative inputs. The single-branch and joint binary HiGHS runs used 60-second limits and returned objective and bound 44 and 51, respectively.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskElevenProfileMinimum; axioms [Quot.sound, propext, Classical.choice]; kernel re-checked 1730 constants
targets / wires / comparisons / distinct / minimal 251 46 23092 12468 86
minimum and selected row indices 44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 50, 51, 53, 333]
forced positives / minimum for pure positive and pure negative clauses 38 42 2
positives / negatives / extendible positive sets / suites 42 2 2 195
```

[One-file wire-11 proof](https://github.com/seankim96/pequalnp-proofs/commit/9d484d54ead5c2a480e3bdbd63849c1dc4e9cb21). Both Lean files passed the plain-source guard, allowed-import check, official check mode and hash replay for the 87 definition sources and each theorem source. Used pinned Lean 4.36.0 in checker checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906; verifier, checker, toolchain and definition sources match upstream 6e022445a734a202e3210f0803289d43b31a8a89.

## Physical SAT searches and next case

On the fixed physical prefix, CaDiCaL used all positives, operator and shared-guard bounds and at least 19 guard reads. Two 90-second runs used negative seeds (1,2,39,317,434) and (1,33,43). The 180-second run used the five negatives from the new 51-row common suite. All three ended UNKNOWN with zero decoded candidates. The conditional exclusions come from the separate integer certificates. The refreshed frontier and its digest follow.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(11,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(11,45) with at least 19 ANDs reading wire 32: UNKNOWN, 57 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(11,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-11-19-mask2-grouped-90.jsonl.gz [(20, 29), (21, 24)]
case35-h19-11-19-mask2-weighted-90.jsonl.gz []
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
ranks / sha256 10136 ac91adbe2a52d3ef03fedb05430c0f14799352f899c5a2761d1d99a0d7f8c25b
covered / residual / maximal 1523 1062 888
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 208 247
mask / distinct / distinct missing / layouts missing 3 531 27 46
double-masked maximal representatives 23
next / down-set (13, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2711 341878 14 194 14 194 78 ac3ec96bb744700cae983a20fc2c90cb910a740562c6ac6035a8a02a1481b1d3
survivors with marginal but no common-pool coverage 0
```

## Reproduction

With CADICAL pointing to the pinned executable, run from the research checkout:

```sh
s=research/results/case35-h19-11-19-mask2
j=research/results/case35-h19-joint
python research/order3_case35_joint_profile_minimum.py "$j-tests-90.json" --branch-bound "$j-branch-minimum-90.json" --extensions "$j-optimal-extensions-90.json" --solver "$CADICAL"
PYTHONPATH=research python - <<'PYDROP'
from pathlib import Path
from order3_case35_joint_profile_minimum import families, ARCHIVES, inclusion_minimal, count_suites
groups, _ = families(Path('research/results'), sorted(ARCHIVES))
for omitted in (11, 0, 1):
    masks = inclusion_minimal(set.union(*(v for w, v in groups.items() if w != omitted)))
    forced = [m.bit_length()-1 for m in masks if m.bit_count() == 1]
    print('omitted', omitted, 'optima', count_suites(masks, forced, 51))
PYDROP
python research/order3_case35_mask_three_profile_minimum.py --wire 11
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-89.json.gz" 50a92158c454d5552e4c91595ac293a26d3c7d29958364816194f0d9ac914e98 "$s-grouped-90.jsonl.gz" "$s-weighted-90.jsonl.gz" --case 11 19 2
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 11 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 11 45 --all-positives --negative-seed 1 --negative-seed 33 --negative-seed 43 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 11 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
# research checkout root
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-11-19-mask2-postmask-frontier-89.json.gz
h=50a92158c454d5552e4c91595ac293a26d3c7d29958364816194f0d9ac914e98
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-11-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-90.jsonl.gz" --pair 11 19 --mask 2 >/tmp/disc90
python -u "$p" verify "$f" "$h" "$s-grouped-90.jsonl.gz" --pair 11 19 --mask 2 --output /tmp/left90.gz >/tmp/ver90
h=$(gzip -dc /tmp/left90.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left90.gz "$h" "$s-weighted-90.jsonl.gz" --pair 11 19 --mask 2 >/tmp/wgt90
python -u "$p" verify /tmp/left90.gz "$h" "$s-weighted-90.jsonl.gz" --pair 11 19 --mask 2 --output /tmp/last90.gz >/tmp/end90
if grep -q 'union, maximal 0 0 0 0' /tmp/end90; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-89.json.gz" 290e2cc276d5153c4305c186b298ae690f6003b11f816c34b5c1fb585690acc7 90 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --ledger "$s-grouped-90.jsonl.gz" --ledger "$s-weighted-90.jsonl.gz" >/tmp/all90
fi
```

Copy each proof and its exact expected statement to the checker checkout and run:

```sh
for name in PlaneCase35MaskElevenProfileMinimum PlaneCase35ElevenBranchTestBalance; do
  node tools/check-lean.mjs "lean/PEqualNP/Research/$name.lean" "research/statements/$name.txt" check || exit 1
done
```
