# L-meta-2625 · checkpoint 88 · wire 9 OR (wire 19 AND wire 32)

Parent f6353cd61c8e0d54aaffaadd33bf53dc423d0d64. The public meta-complexity program exported at 2026-11-30T00:21:04.065Z lists node 2625 as conjectural. The targeted desk returned no free unit. No lease obtained, renewed, or released. Reviewed 116 fork branches and the account's upstream PRs. Both #7762 and #8170 are merged with checker acceptance. The unrestricted 63-gate question remains open.

## Conditional sixth-AND exclusion

Fix the physical prefix in the SAT commands below, exactly 19 guard-reading ANDs, ten ordinary ANDs and a suffix OR budget of 19. Use the 52 positive and 468 negative boundary inputs. The parent archive gives 237 independent and 41 dependent products, 262 distinct, 102 maximal. Four-worker grouped discovery used width four and recursive bisection. Exact integer replay of 54 records removed all but six dependent products. They have one maximal representative, 0x240b000000. A separate weighted search found a floor of 20 for it, and integer replay then excluded all six. The weighted objectives were limited to 12 seconds each. See the exact minimum subcover within these ledgers below.

```text
group size, passed: [((2, False), 1), ((4, False), 16), ((4, True), 9)]
group size, passed: [((1, True), 2), ((2, False), 12), ((2, True), 20)]
group size, passed: [((1, False), 1), ((1, True), 23)]
floor histogram [(20, 21), (21, 33)]
independent, dependent, union, maximal 0 6 6 1 32a44f2bd0bf08cbaeb337e7aa8424c2092c5ded306d502df81b617a9332bf18
0x240b000000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 262 55 52
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55]
```

## Least number of distinguishing inputs

Compare all 262 target products with 46 existing wires, either directly or masked by wire 32. A discrepancy loses a required positive or introduces a forbidden negative. From 24,104 comparisons the replay reconstructs 12,931 distinct mismatch masks, then checks the 71 inclusion-minimal masks against the literal Lean statement.

**Pinned Lean theorem.** Exactly 44 of the 520 rows suffice to hit the 71 masks. The upper bound gives an explicit row set. Thirty-seven singleton masks force 37 rows. A restriction to 13 additional masks translates each remaining row to one of 12 profiles. The checker verifies the translation, exhaustion of all covers with at most six profiles, and the final cardinality argument. This theorem concerns distinguishing the specified donor comparisons. The connection to the physical masks and the sixth-AND exclusion are independently replayed computations.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskNineProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
```

Checker checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906, pinned Lean 4.36.0; checker, verifier, toolchain and definition sources matched upstream d9c5f01525bae944b5ad809c7f204194d3d1e160. The plain-source, import and manifest checks passed. [Single-file theorem](https://github.com/seankim96/pequalnp-proofs/commit/4a6bb0bdd849faef641698b1358d4481d0170d88).

**Smallest equally demanding comparison family.** A set of 47 actual comparisons over 46 targets and six donors still requires 44 rows. The critical archive supplies a 43-row cover after every single deletion. For the converse the core-bound archive supplies 51 suites of at most 43 rows. A demanding subfamily must hit every set of mask indices missed by those suites. The minimum such hitting set has size 47. This lower bound extends to any physical subfamily by replacing each mask by a contained minimal mask. Of the 432 minimum-size candidate families left by these tests, precisely two of the 71-mask subfamilies need 44 rows. A greedy preliminary family had 50 comparisons; the 100-second blocker search improved it to the matching lower bound, using about 13 seconds. The exact Python replay below is independent of discovery.

The two independent counts of optimum row suites give 195,534 with 41 positives and three negatives, and 216 with 42 positives and two negatives. Total 195,750. A separate zero-gap binary HiGHS solve (60-second limit) obtained objective and bound 44. For the LP relaxation (60-second limit), replay of the stored rational primal and dual verifies value 128/3, strictly less than 43. Rounding that relaxation alone does not give the integer minimum of 44.

```text
deletion-critical physical comparisons / minimum 47 44
distinct blockers / minimum comparisons preserving row minimum 51 47
mandatory mask indices / candidates after blockers / optimum minimal-mask families 39 432 2
fractional cover numerator / denominator 256 6
targets / wires / comparisons / distinct / minimal 262 46 24104 12931 71
minimum and selected row indices 44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 24, 25, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 51, 54, 59, 71]
forced positives / minimum for pure positive and pure negative clauses 37 41 2
positives / negatives / extendible positive sets / suites 41 3 3 195534
positives / negatives / extendible positive sets / suites 42 2 1 216
```

## Direct physical 63-gate searches and handoff

The two CaDiCaL runs each had 90 seconds and used all positive rows, operator bounds, shared guard budget and at least 19 guard reads. The first used negative seeds 1,2,39,317,434. The second used 1,33,43. Their individual verdicts and the updated census follow.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(9,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(9,45) with at least 19 ANDs reading wire 32: UNKNOWN, 57 encoded rows, 0 decoded candidates
case35-h19-9-19-mask2-grouped-88.jsonl.gz [(20, 21), (21, 33)]
case35-h19-9-19-mask2-weighted-88.jsonl.gz [(20, 1)]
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
ranks / sha256 10034 e1711391d294fe767a9b0fe4bb6fb902c58ed39bf80c73d77a1aa7a6bab02977
covered / residual / maximal 1517 1068 890
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 214 253
mask / distinct / distinct missing / layouts missing 3 531 27 46
double-masked maximal representatives 23
next / down-set (10, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342344 200 198 67 253 120 4a74945cac2ff58b33d897dc96aebaca25689bf75ab8d6993d30ce0b173f2e7d
survivors with marginal but no common-pool coverage 0
```

## Replay

From the research checkout, with CADICAL set to the pinned solver:

```sh
s=research/results/case35-h19-9-19-mask2
python research/order3_case35_mask_three_profile_minimum.py --wire 9 --critical "$s-critical-88.json" --core-bound "$s-core-bound-88.json" --fractional "$s-fractional-88.json"
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-87.json.gz" 015d12d35c18e9c56f34fe567fdc2e1a1c4d00614fc94598d4333fa3217735c3 "$s-grouped-88.jsonl.gz" "$s-weighted-88.jsonl.gz" --case 9 19 2
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 9 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 9 45 --all-positives --negative-seed 1 --negative-seed 33 --negative-seed 43 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
# from the research checkout root
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-9-19-mask2-postmask-frontier-87.json.gz
h=015d12d35c18e9c56f34fe567fdc2e1a1c4d00614fc94598d4333fa3217735c3
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-9-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-88.jsonl.gz" --pair 9 19 --mask 2 >/tmp/disc88
python -u "$p" verify "$f" "$h" "$s-grouped-88.jsonl.gz" --pair 9 19 --mask 2 --output /tmp/left88.gz >/tmp/ver88
h=$(gzip -dc /tmp/left88.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left88.gz "$h" "$s-weighted-88.jsonl.gz" --pair 9 19 --mask 2 >/tmp/wgt88
python -u "$p" verify /tmp/left88.gz "$h" "$s-weighted-88.jsonl.gz" --pair 9 19 --mask 2 --output /tmp/last88.gz >/tmp/end88
if grep -q 'union, maximal 0 0 0 0' /tmp/end88; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-87.json.gz" 4f9d80535cfe9e1cfce957a949bc3d24a2ba6bb6312100530aed3b24ea34dcc0 88 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --ledger "$s-grouped-88.jsonl.gz" --ledger "$s-weighted-88.jsonl.gz" >/tmp/all88
fi
```

From the checker checkout with the theorem and statement in place:

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskNineProfileMinimum.lean research/statements/PlaneCase35MaskNineProfileMinimum.txt check
```
