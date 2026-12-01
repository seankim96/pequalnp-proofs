# Checkpoint 132 · L-meta-2625 · OR(AND(14,32),36)

Parent commit 70f95bfbdd05d1291909e87ebea83b2132864eae. The project export at 2026-12-01T20:23:40.484Z lists L-meta-2625 as a conjecture. Checked 177 existing fork heads, and open upstream PRs by seankim96. #7762 and #8170 were accepted and merged, with no outstanding change request. No open author PR. Upstream #7659 was merged as a reduction to finite wiring search. The unit asks for the existence of a size-at-most-63 monotone separator; a uniform impossibility proof for all such circuits would refute that existence claim. No desk lease acquired for this auxiliary case and no other lease touched. One-file fork commit 88403f0b0ce88f9e57a874a5ea95c9effd9ac848. The desk accepts unit proofs and authorized reductions. This independent auxiliary theorem has no separate desk unit.

## Case and outcome

Case 35, fixed prefix, third OR with inputs 14 and 36 and mask 1 on the first input. The resulting column is (wire 14 AND guard wire 32) OR wire 36. Exactly 19 ANDs read wire 32, ten ordinary ANDs occur, and at most 19 ORs remain in the suffix. The sixth ordinary AND had 59 independent products and seven dependent products, with six shared. Of 60 distinct products, 36 were maximal under the inherited order.

Grouped discovery used width four and four workers, bisecting failed groups, followed by integer replay. All 15 records passed, so zero products needed the weighted MILP fallback (configured ceiling 12 seconds per objective). On these signed test columns, 40 products have a best recorded floor of 20 suffix ORs and 20 have a best recorded floor of 21. Both floors exceed the available 19. This excludes the specified branch under the inherited reduction. The unrestricted 63-gate question remains open.

Separately, CaDiCaL received a 180-second search budget for a physical realization with AND(14,32) at wire 45 and OR(36,45) at wire 46. This probe permits at least 19 guard reads. Its exact output is below. The probe fixes one realization and operates independently of the exact-count certificate argument.

## Irredundant test suite

For each candidate product p, form its set of accepting pairs among the 15 replayed donor pairs. A pair must supply both the anchor AND(3,15) and p, allowing either donor to be read directly or through guard 32. Signed domination preserves required bits on all 52 positive rows and introduces no extra bits on the 468 negative rows. The 60 products have 17 distinct acceptance sets. Choose one product per inclusion-minimal acceptance set.

For every selection from this catalog, the resulting 15 tests are equivalent to all 60. For each retained test q, the menu of all pairs failing q passes the other 14 retained tests and fails the full suite. Lean checks both directions and verifies the distinguishing menus. It also proves global optimality among all lists of products drawn from the 60. For each of the 15 distinct minimal acceptance sets, a sufficient suite must contain a product with precisely that acceptance set: otherwise all donors outside the set would pass the proposed suite while missing its representative. A sufficient suite therefore has length at least 15, including if it uses different representatives. The theorem concerns this finite catalog. Integer replay and the census separately connect the catalog to the restricted circuit exclusion.

Pinned Lean 4.36.0 and repository checker at 28164b458838a782a295f813b2160036f737cbe7. Compared toolchain, checker, manifest and definitions with upstream ad5b92fda8bd41902bf68d5821aaf50a825dd0e0. ACCEPTED (check): PEqualNP.Research.PlaneCase35Fourteen36MaskedCore; axioms [Classical.choice, propext, Quot.sound]; kernel re-checked 2158 constants.

```text
group size, passed: [((4, False), 5), ((4, True), 4)]
group size, passed: [((2, False), 1), ((2, True), 9)]
group size, passed: [((1, True), 2)]
floor histogram [(20, 10), (21, 5)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
targets / pools / signatures / irredundant tests 60 15 17 15
best suffix OR floors {20: 40, 21: 20}
menus checked / full covers / witnessed omissions 32768 1 15
PlaneCase35Fourteen36MaskedCore 95 verified source hashes
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(14,32) then OR(36,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-14-36-mask1-grouped-132.jsonl.gz [(20, 10), (21, 5)]
case35-h19-14-36-mask1-weighted-132.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (14, 36, 1) 2649 331883 0 0 0
ranks / sha256 11834 552dbd59b5d5df5c7a53f91d74493dec05c7b46ef13d121eac6c21eaf17fa8bf
covered / residual / maximal 1631 954 844
mask / distinct / distinct missing / layouts missing 0 969 778 781
mask / distinct / distinct missing / layouts missing 1 897 206 226
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (14, 42, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332741 64 350 64 350 141 55b9abf12bba2c63ce4c8fe2f1c18be602885804856457e6db7f6163f4058920
survivors with marginal but no common-pool coverage 0
```

## Replay

From the cumulative research branch. The full census command below rechecks all historical cases. The incremental run authenticated the previous archive and verified its coverage counts and next case before appending the new certificates.

```bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-14-36-mask1-postmask-frontier-131.json.gz
h=076d336897ff5c1191940294f32390d3e617e26e8254b2d498d50aef48f2ce8c
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-14-36-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-132.jsonl.gz" --pair 14 36 --mask 1 >/tmp/disc132
python -u "$p" verify "$f" "$h" "$s-grouped-132.jsonl.gz" --pair 14 36 --mask 1 --output /tmp/left132.gz >/tmp/ver132
h=$(gzip -dc /tmp/left132.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left132.gz "$h" "$s-weighted-132.jsonl.gz" --pair 14 36 --mask 1 >/tmp/wgt132
python -u "$p" verify /tmp/left132.gz "$h" "$s-weighted-132.jsonl.gz" --pair 14 36 --mask 1 --output /tmp/last132.gz >/tmp/end132
OPENBLAS_NUM_THREADS=1 python research/order3_case35_fourteen36_masked_core.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fourteen36MaskedCore.lean research/statements/PlaneCase35Fourteen36MaskedCore.txt check
set -eu
r=research/results
s=$r/case35-h19-14-36-mask1
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-131.json.gz" "1bd5807a5fb9af99128f1c189a09d4cdac0be05c82764e7f1bddceed7cb41601" 132 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --skip-empty --ledger "$s-grouped-132.jsonl.gz" --ledger "$s-weighted-132.jsonl.gz" >/tmp/all132
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 14 32 --after-fifteen OR 36 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit132.txt --solver "$CADICAL"
```

Uncompressed SHA-256

```text
e66cd51ec4ab6db707d81732456b6cbbe54e818b0d6d64fe6b1ddbbedc74427c  case35-h19-14-36-mask1-grouped-132.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-14-36-mask1-weighted-132.jsonl.gz
55b9abf12bba2c63ce4c8fe2f1c18be602885804856457e6db7f6163f4058920  case35-h19-14-42-mask0-postmask-frontier-132.json.gz
552dbd59b5d5df5c7a53f91d74493dec05c7b46ef13d121eac6c21eaf17fa8bf  case35-h19-postmask-ranks-132.json.gz
```
