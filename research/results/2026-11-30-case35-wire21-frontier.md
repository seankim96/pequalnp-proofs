# L-meta-2625 · checkpoint 97 · wire 21

Parent research commit cd2844708bc46f0a27e04930d98522c93c0297af. The November 30 project export listed the unit as conjectural. Its desk entry returned not_open / set_aside. No lease acquired or released. Inspected the fork heads and the account's upstream PRs. PRs 7762 and 8170 are merged, both with checker acceptance and no outstanding request in their discussions. The project accepts one-file proofs of desk units and reductions of eligible leased units. These narrower lemmas were prepared on the fork.

## Exclusion with circuit constraints

Case 35, exactly 19 guard-reading ANDs, ten ordinary ANDs, at most 19 suffix OR gates. The third OR is wire 21 OR (wire 19 AND guard 32). The input table is 52 positive rows followed by 468 negative rows. The authenticated starting frontier contains 111 independent and 11 dependent sixth ordinary AND products, with 111 distinct products and 67 maximal representatives. Four-worker grouped search began with groups of four and split unsuccessful groups. Replaying all 26 certificates produced 18 OR floors of 20 and eight of 21. Their coverage leaves no product at an OR budget of 19. The weighted phase received an empty frontier. The physical exclusion and certificate replay were computed in Python.

Separately, CaDiCaL had 180 seconds with the same fixed prefix, all positives, five seeded negatives, operator bounds, a shared guard and at least 19 guard reads. The search returned UNKNOWN on 59 encoded rows with zero decoded circuit candidates. The unrestricted 63-gate question remains open.

## Verified implication between test families

For each branch, compare every candidate product with 46 donors in raw and guarded form. A row suite passes the branch if it meets the mismatch mask of every comparison. The Lean implication theorem proves that any suite passing the wire-3 and wire-14 tests also passes the wire-21 tests. Two explicit suites establish that either earlier branch alone can miss a wire-21 requirement. The proof finds an earlier mask contained in each target mask and transfers hits by associativity of bitwise AND. Python reconstructs the exact literals from the three frontiers.

Across the 17 previously recorded branches, exact enumeration gives 16 sufficient pairs and zero sufficient single branches. For every insufficient single branch, the complement within the 520 rows of a target mask containing no source mask is a counterexample. Adding wire 21 leaves the same 117 joint minimal masks over 320,436 comparisons. Thus all earlier joint optima and, more generally, the complete family of passing joint suites of every size are preserved. Exhaustive subset enumeration gives one smallest set of branches that supplies all 117 joint minimal masks. It uses 15 branches, omitting wires 2, 13 and 21 from the 18.

## Minimum for wire 21 alone

The 10,212 comparisons yield 6,302 distinct masks and 73 inclusion-minimal masks. The pinned checker verified an explicit 48-row cover and proved every cover has at least 48 rows. There are 45 forced rows, with at least three more required. HiGHS returned matching primal and dual bounds of 48 with a 60-second limit. Independent enumerations using incidence profiles and inclusion-exclusion count 3,341 optimum suites, comprising 3,285 with 46 positive and two negative rows and 56 with 47 positive and one negative row.

## Artifacts and resumption

One-file contribution branches based on upstream 9fc1784b69b2d01350d9391c5afacf0f3e7ee3b8. Both Lean 4.36.0 checker manifests were verified against the source hashes.

- Implication commit a2c09839cd1dfed3c61f23417209fd326cf1055d.
- Minimum commit 88111fd1c9b0f116e8a7b12699ab0b20896a25fc.

```text
2026-11-30T09:26:05.934Z [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]
ACCEPTED (check): PEqualNP.Research.PlaneCase35WireTwentyOneProfileImplication; axioms [propext, Quot.sound]; kernel re-checked 1718 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskTwentyOneProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
ranks / sha256 10390 4afe65a3cc2c319bef7d6e789dcd65f387730690ae549ca5724069189d0adbef
covered / residual / maximal 1547 1038 880
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 228 248
mask / distinct / distinct missing / layouts missing 2 669 187 226
mask / distinct / distinct missing / layouts missing 3 531 24 40
double-masked maximal representatives 22
next / down-set (19, 22, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342337 5 101 3 101 63 3ed7d92b29efed6bff727d26851a0bd20d8997ce16455d6a1f57a97f486096e4
survivors with marginal but no common-pool coverage 0
```

## Reproduce

From a fresh research checkout, set CADICAL to cadical in the pinned toolchain.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 21 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-21-mask1-postmask-frontier-96.json.gz
h=d10e3e15d8b54f2eca67346a86653a663c813a41a267db15ffee2f664f2bf910
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-21-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-97.jsonl.gz" --pair 19 21 --mask 1 >/tmp/disc97
python -u "$p" verify "$f" "$h" "$s-grouped-97.jsonl.gz" --pair 19 21 --mask 1 --output /tmp/left97.gz >/tmp/ver97
h=$(gzip -dc /tmp/left97.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left97.gz "$h" "$s-weighted-97.jsonl.gz" --pair 19 21 --mask 1 >/tmp/wgt97
python -u "$p" verify /tmp/left97.gz "$h" "$s-weighted-97.jsonl.gz" --pair 19 21 --mask 1 --output /tmp/last97.gz >/tmp/end97
if grep -q 'union, maximal 0 0 0 0' /tmp/end97; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-96.json.gz" baa1e38d193b7594c6f918f4a7afccd35c7070d5f00e542f65d4e55bbf56696f 97 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --skip-empty --ledger "$s-grouped-97.jsonl.gz" --ledger "$s-weighted-97.jsonl.gz" >/tmp/all97
fi
python research/order3_case35_wire21_profile_implication.py
python research/order3_case35_mask_three_profile_minimum.py --wire 21
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35WireTwentyOneProfileImplication.lean research/statements/PlaneCase35WireTwentyOneProfileImplication.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskTwentyOneProfileMinimum.lean research/statements/PlaneCase35MaskTwentyOneProfileMinimum.txt check
```

```text
group size, passed: [((3, False), 1), ((4, False), 7), ((4, True), 9)]
group size, passed: [((1, True), 1), ((2, False), 1), ((2, True), 14)]
group size, passed: [((1, True), 2)]
floor histogram [(20, 18), (21, 8)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(21,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
targets / wires / comparisons / distinct / minimal 111 46 10212 6302 73
minimum and selected row indices 48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 59]
forced positives / minimum for pure positive and pure negative clauses 45 46 0
positives / negatives / extendible positive sets / suites 46 2 2 3285
positives / negatives / extendible positive sets / suites 47 1 8 56
positives / negatives / extendible positive sets / suites 48 0 0 0
physical comparisons / joint minimal masks 320436 117
sufficient single branches / sufficient pairs 0 16
pairs [(3, 14), (5, 13), (5, 14), (8, 13), (8, 14), (9, 14), (10, 13), (11, 14), (13, 14), (13, 15), (13, 16), (13, 18), (14, 15), (14, 16), (14, 18), (14, 20)]
smallest branch families giving all joint constraints 15 [(0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 18, 20)]
```
