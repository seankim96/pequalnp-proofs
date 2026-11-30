# L-meta-2625 · checkpoint 89 · a common test suite for seven guarded branches

Parent research commit acde26c0528920c4bf5d6b63c012b0f76bd96d40. The public meta-complexity program at 2026-11-30T01:28:19.321Z lists node 2625 as conjectural. The targeted desk returned gap null (not open), so there was no lease to renew, release, or submit against. Reviewed 117 fork branches and the four authored upstream PRs. Both #7762 and #8170 are merged with checker acceptance and no actionable comments. The unrestricted 63-gate question remains open.

## A shared minimum of 51 test rows

Use the case-35 third OR columns wire i OR (wire 19 AND wire 32) for i in 3, 4, 5, 6, 8, 9, 10, with their respective authenticated sixth-AND frontiers. For each product, compare to every existing donor, both raw and masked by wire 32. A mismatch loses a required positive output or introduces a forbidden negative output. The replay reconstructs 153,272 physical comparisons, 82,954 distinct mismatch masks, and 90 inclusion-minimal masks. It checks the 90 against the literal Lean theorem.

One fixed suite of 51 of the 520 rows detects every comparison across all seven branches. **It is impossible to reduce it to 50.** Forty-five singleton masks force 45 rows. To prove that six more are necessary, the Lean proof uses 14 further constraints and maps the remaining rows to 20 profiles. The kernel checks the translation and exhausts the covers with five profiles. It also checks an explicit 51-row upper-bound witness.

Every minimum common suite uses exactly 46 positive and five negative inputs. There are 334,413 such suites. The replay enumerates the positive choices outside the forced set, then counts negative completions by partitioning on the first selected row that meets an uncovered requirement. This count is computational. A separate inclusion-exclusion/profile enumeration on the joint instance was stopped after processing the first positive-count class and supplied no independent total.

**How many branches actually force this minimum?** Four suffice: wires 3, 8, 9 and 10 already need 51 rows. Every triple among the seven admits a suite of at most 50. The branch-minimum archive supplies all 35 suites and the lower-bound certificate for the four-branch group. The standalone Python replay checks each suite and proves the residual lower bound by exact integer recursion. This statement about the least number of branches is a separate computational result. The seven-branch Lean theorem concerns the row minimum for the 90 literal masks.

Discovery used a binary HiGHS model with a 60-second cap for the joint row minimum; the seven-way union and an independently replayed certificate both give 51. Branch subsets used a six-second cap per binary model and three seconds per trial removal during core shrinking. These exploratory solves are unnecessary for replay.

```text
branches / comparisons / distinct / minimal 7 153272 82954 90
forced / additional / exact joint minimum 45 6 51
positives / negatives / joint suites 45 6 0
positives / negatives / joint suites 46 5 334413
positives / negatives / joint suites 47 4 0
positives / negatives / joint suites 48 3 0
positives / negatives / joint suites 49 2 0
positives / negatives / joint suites 50 1 0
positives / negatives / joint suites 51 0 0
forced / additional / exact joint minimum 45 6 51
least branches retaining joint minimum / witness 4 [3, 8, 9, 10]
ACCEPTED (check): PEqualNP.Research.PlaneCase35SevenBranchProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
```

[One-file joint proof](https://github.com/seankim96/pequalnp-proofs/commit/1673e9d8327af1cc425c689d1554dfcb8a17a3b4).

## Conditional exclusion for the new branch (10,19,2)

Fix the physical prefix in the commands below, exactly 19 guard-reading ANDs, ten ordinary ANDs and a suffix OR budget of 19. Work over the 52 positive and 468 negative boundary rows. The starting archive has 198 independent and 67 dependent products, 253 distinct, 120 maximal. Four workers tried groups of four with recursive bisection. Exact replay of 49 integer certificates gives 31 OR floors of 20 and 18 floors of 21. All 253 products are excluded under these assumptions. Among these 49 certificates the exact minimum subcover has size 45. The weighted fallback had no residual products.

```text
group size, passed: [((4, False), 13), ((4, True), 17)]
group size, passed: [((2, False), 6), ((2, True), 20)]
group size, passed: [((1, True), 12)]
floor histogram [(20, 31), (21, 18)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 253 49 45
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48]
```

For this branch alone, exactly 46 rows suffice for the 88 inclusion-minimal masks. Forty singleton masks force rows, and the Lean theorem proves the additional six using 17 requirements and 26 profiles. The 46-row upper bound is explicit. The 23,276 physical comparisons generate 12,644 distinct masks; Python checks the exact list against the theorem. A 60-second binary HiGHS solve gave objective and bound 46. The rational primal and dual give an LP optimum of 89/2.

A smallest equally demanding comparison family has 50 comparisons. Its physical realization uses 50 targets and five donors; the archive has a 45-row witness for each deletion. The 89 blocker witnesses require at least 50 mask indices. Replacing a physical mask with a contained minimal one extends this lower bound to all physical subfamilies. The 100-second discovery search obtained matching bounds. Of the 384 minimal-mask families surviving the blocker test at size 50, exactly nine need all 46 rows. The exact replay also counts 9,979 optimum suites.

```text
deletion-critical physical comparisons / minimum 50 46
distinct blockers / minimum comparisons preserving row minimum 89 50
mandatory mask indices / candidates after blockers / optimum minimal-mask families 40 384 9
fractional cover numerator / denominator 89 2
targets / wires / comparisons / distinct / minimal 253 46 23276 12644 88
minimum and selected row indices 46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 61, 92]
forced positives / minimum for pure positive and pure negative clauses 40 43 2
positives / negatives / extendible positive sets / suites 43 3 1 9061
positives / negatives / extendible positive sets / suites 44 2 1 918
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskTenProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
```

[One-file wire-10 proof](https://github.com/seankim96/pequalnp-proofs/commit/9511d9c8dcc619e3e07fcf9c4a308ce4538f25f6). Both Lean files passed the repository's pinned Lean 4.36.0 checker in check mode, plain-source guard, allowed-import check, and hash replay against all 87 definition sources and the theorem source. Checker checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906; the checker, verifier, toolchain and definition sources match upstream 23a23f0f559f25518eaa6577871f3853de414d5f.

## Physical search and handoff

Both direct CaDiCaL runs used the specified physical prefix, all positive rows, operator and shared-guard bounds, at least 19 guard reads, and a 90-second cap. The negative seeds were (1,2,39,317,434) and (1,33,43). A third search used the five negative inputs from the joint 51-row witness (indices 94,121,147,171,355), all positives, and a 180-second budget. Its actual verdict is recorded below. The following log identifies the next frontier and its digest.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(10,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(10,45) with at least 19 ANDs reading wire 32: UNKNOWN, 57 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(10,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-10-19-mask2-grouped-89.jsonl.gz [(20, 31), (21, 18)]
case35-h19-10-19-mask2-weighted-89.jsonl.gz []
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
ranks / sha256 10083 290e2cc276d5153c4305c186b298ae690f6003b11f816c34b5c1fb585690acc7
covered / residual / maximal 1520 1065 889
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 211 250
mask / distinct / distinct missing / layouts missing 3 531 27 46
double-masked maximal representatives 23
next / down-set (11, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342344 199 198 70 251 117 50a92158c454d5552e4c91595ac293a26d3c7d29958364816194f0d9ac914e98
survivors with marginal but no common-pool coverage 0
```

## Reproduction

From the research checkout with CADICAL set to the pinned solver:

```sh
s=research/results/case35-h19-10-19-mask2
j=research/results/case35-h19-joint
python research/order3_case35_joint_profile_minimum.py "$j-tests-89.json" --branch-bound "$j-branch-minimum-89.json"
python research/order3_case35_mask_three_profile_minimum.py --wire 10 --critical "$s-critical-89.json" --core-bound "$s-core-bound-89.json" --fractional "$s-fractional-89.json"
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-88.json.gz" 4a74945cac2ff58b33d897dc96aebaca25689bf75ab8d6993d30ce0b173f2e7d "$s-grouped-89.jsonl.gz" "$s-weighted-89.jsonl.gz" --case 10 19 2
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 10 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 10 45 --all-positives --negative-seed 1 --negative-seed 33 --negative-seed 43 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 10 45 --all-positives --negative-seed 94 --negative-seed 121 --negative-seed 147 --negative-seed 171 --negative-seed 355 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
# from the research checkout root
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-10-19-mask2-postmask-frontier-88.json.gz
h=4a74945cac2ff58b33d897dc96aebaca25689bf75ab8d6993d30ce0b173f2e7d
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-10-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-89.jsonl.gz" --pair 10 19 --mask 2 >/tmp/disc89
python -u "$p" verify "$f" "$h" "$s-grouped-89.jsonl.gz" --pair 10 19 --mask 2 --output /tmp/left89.gz >/tmp/ver89
h=$(gzip -dc /tmp/left89.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left89.gz "$h" "$s-weighted-89.jsonl.gz" --pair 10 19 --mask 2 >/tmp/wgt89
python -u "$p" verify /tmp/left89.gz "$h" "$s-weighted-89.jsonl.gz" --pair 10 19 --mask 2 --output /tmp/last89.gz >/tmp/end89
if grep -q 'union, maximal 0 0 0 0' /tmp/end89; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-88.json.gz" e1711391d294fe767a9b0fe4bb6fb902c58ed39bf80c73d77a1aa7a6bab02977 89 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --ledger "$s-grouped-89.jsonl.gz" --ledger "$s-weighted-89.jsonl.gz" >/tmp/all89
fi
```

From the checker checkout, copy each named theorem and its statement in place and run:

```sh
for name in PlaneCase35MaskTenProfileMinimum PlaneCase35SevenBranchProfileMinimum; do
  node tools/check-lean.mjs "lean/PEqualNP/Research/$name.lean" "research/statements/$name.txt" check || exit 1
done
```
