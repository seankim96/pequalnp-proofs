# L-meta-2625 · checkpoint 87 · wire 8 OR (wire 19 AND wire 32)

Parent research commit e7cbffd36798c2666fc2a7dc250d42489f9892c9. The map at 2026-11-29T23:27:40.441Z listed the assignment as conjectural. The targeted desk returned gap null (not open to this session). No lease acquired, renewed or released. The account had 115 fork branches and four upstream PRs. Both #7762 and #8170 were merged, with no actionable review comments. The unrestricted 63-gate question remains open.

## Restricted case 35

Fix the physical prefix in the reproduction commands below, 19 guard-reading ANDs, ten ordinary ANDs and a suffix OR budget of 19. Test all 52 positive and 468 negative boundary inputs. The previous frontier for the sixth ordinary AND contains 204 independent and 62 dependent products, with 250 distinct products and 122 maximal products. Discovery used four workers, batches of four and recursive bisection. Independent integer replay gave 27 certificate floors of 20 and 23 of 21. All exceed 19. The exact minimum cover using those 50 certificates has size 45. The weighted fallback (12-second limit per objective) had no remaining products. This excludes the specified branch under these restrictions.

```text
group size, passed: [((2, True), 1), ((4, False), 13), ((4, True), 17)]
group size, passed: [((2, False), 6), ((2, True), 20)]
group size, passed: [((1, True), 12)]
floor histogram [(20, 27), (21, 23)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 250 50 45
one-based lines across the supplied ledgers [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50]
```

## Minimum tests and comparison families

Compare each of the 250 products to each of 46 donor wires, raw or masked by wire 32. A mismatch means losing a required positive or introducing a forbidden negative. Replaying all 23,000 comparisons yields 12,583 distinct row masks, 91 inclusion-minimal. The replay checks these 91 against the Lean statement.

**Lean theorem.** Exactly 45 of the 520 rows are necessary and sufficient to hit the 91 literal masks. An explicit 45-row set hits all of them. The singleton masks force 39 rows. Eight additional constraints on the unforced rows are mapped to eight profiles. Two are mandatory, and two disjoint triangles each require two profiles. The kernel checks the translation and rejects all five-profile covers.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskEightProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
```

Used pinned Lean 4.36.0 and official check mode. Checked the allowed import, the plain-source guard, the statement, and all source hashes in the checker manifest. Checker checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906; the verifier, checker, definition manifest and toolchain match upstream 6f039d6cbac1c7889936b9365e3f1b358e322b82. [One-file theorem commit](https://github.com/seankim96/pequalnp-proofs/commit/d7c434f5b77e6fdbaa7e35338714b27bcbc122ba).

**Separate exact computation.** A smallest physical comparison family that still requires 45 rows has 47 comparisons. The critical certificate lists 47 actual comparisons over 47 targets and five donor wires. It gives a 44-row witness after deleting each comparison. To certify global minimum size, the blocker certificate supplies 66 test sets of at most 44 rows. Any equally demanding minimal-mask family must contain a mask missed by each of those 66 sets. Exact hitting-set search yields a lower bound of 47. Replacing each physical mask by a contained minimal mask extends the lower bound to arbitrary comparisons. Of the 297 candidate families of 47 minimal masks surviving the blocker tests, exactly three really need 45 rows. The 100-second certificate discovery budget ended on matching bounds.

There is also a short independent lower-bound argument. The rational certificate assigns total weight 44 to rows and weight at least one to each physical mismatch mask. Consider up to 46 comparisons. Up to 44 can be hit individually. Among 45 comparisons any intersecting pair saves one row; 45 pairwise disjoint masks contradict the fractional cover. With 46 comparisons, a triple sharing a row or two vertex-disjoint intersecting pairs save two rows. In the remaining case no row hits more than two masks and the intersection graph has matching number at most one. Its edges either all share a vertex or form a triangle: two incident edges ab and ac can only be met away from a by bc, and no fourth edge can meet all three. The common-vertex case leaves 45 pairwise disjoint masks. The triangle case gives 43 isolated masks plus the triangle; weights one on the isolates and one half on its three masks give a fractional packing of 44.5, contradicting the cover of weight 44. Thus 46 comparisons always admit 44 rows. This argument and the comparison-family counts are separate from the kernel theorem.

The exact replay counts 34,490 minimum suites. A separate binary HiGHS run (60 seconds, zero relative gap) found objective and dual bound 45. The LP relaxation (60-second budget) attained 44. The stored primal and dual certificates use scale six; the replay checks them with integer arithmetic over every physical mask and every row.

```text
deletion-critical physical comparisons / minimum 47 45
distinct blockers / minimum comparisons preserving row minimum 66 47
mandatory mask indices / candidates after blockers / optimum minimal-mask families 40 297 3
fractional cover numerator / denominator 264 6
targets / wires / comparisons / distinct / minimal 250 46 23000 12583 91
minimum and selected row indices 45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 43, 44, 46, 47, 48, 49, 51, 53, 85, 95]
forced positives / minimum for pure positive and pure negative clauses 39 42 2
positives / negatives / extendible positive sets / suites 42 3 2 34360
positives / negatives / extendible positive sets / suites 43 2 1 130
```

## Direct SAT and next frontier

Two 90-second CaDiCaL runs on the physical prefix used all positives, the operator and shared-guard bounds, and at least 19 guard reads. Negative seed lists were (1,2,39,317,434) and (1,33,43). Both ended UNKNOWN with no decoded candidate. The separate restricted integer exclusions above do not change these direct solver verdicts.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(8,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(8,45) with at least 19 ANDs reading wire 32: UNKNOWN, 57 encoded rows, 0 decoded candidates
case35-h19-8-19-mask2-grouped-87.jsonl.gz [(20, 27), (21, 23)]
case35-h19-8-19-mask2-weighted-87.jsonl.gz []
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
ranks / sha256 9979 4f9d80535cfe9e1cfce957a949bc3d24a2ba6bb6312100530aed3b24ea34dcc0
covered / residual / maximal 1514 1071 891
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 217 256
mask / distinct / distinct missing / layouts missing 3 531 27 46
double-masked maximal representatives 23
next / down-set (9, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2704 340538 163 237 41 262 102 015d12d35c18e9c56f34fe567fdc2e1a1c4d00614fc94598d4333fa3217735c3
survivors with marginal but no common-pool coverage 0
```

## Reproduction

From the research checkout, with CADICAL pointing to the pinned executable:

```sh
s=research/results/case35-h19-8-19-mask2
python research/order3_case35_mask_three_profile_minimum.py --wire 8 --critical "$s-critical-87.json" --core-bound "$s-core-bound-87.json" --fractional "$s-fractional-87.json"
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-86.json.gz" ac4a90dda24f745735765e7e1d8a1b0927bc278a957918d2858e8ee4a5026383 "$s-grouped-87.jsonl.gz" "$s-weighted-87.jsonl.gz" --case 8 19 2
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 8 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 8 45 --all-positives --negative-seed 1 --negative-seed 33 --negative-seed 43 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
# research checkout root
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-8-19-mask2-postmask-frontier-86.json.gz
h=ac4a90dda24f745735765e7e1d8a1b0927bc278a957918d2858e8ee4a5026383
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-8-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-87.jsonl.gz" --pair 8 19 --mask 2 >/tmp/disc87
python -u "$p" verify "$f" "$h" "$s-grouped-87.jsonl.gz" --pair 8 19 --mask 2 --output /tmp/left87.gz >/tmp/ver87
h=$(gzip -dc /tmp/left87.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left87.gz "$h" "$s-weighted-87.jsonl.gz" --pair 8 19 --mask 2 >/tmp/wgt87
python -u "$p" verify /tmp/left87.gz "$h" "$s-weighted-87.jsonl.gz" --pair 8 19 --mask 2 --output /tmp/last87.gz >/tmp/end87
if grep -q 'union, maximal 0 0 0 0' /tmp/end87; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-86.json.gz" 41f4415019609edde29605a9070da0a62cbcf1065c4f4b1c1bd7d91d794d6126 87 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --ledger "$s-grouped-87.jsonl.gz" --ledger "$s-weighted-87.jsonl.gz" >/tmp/all87
fi
```

Run in the pinned checker checkout with the theorem and exact statement in place:

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskEightProfileMinimum.lean research/statements/PlaneCase35MaskEightProfileMinimum.txt check
```
