# Case 35, OR(1, AND(19,32)) and minimum row witnesses for wire replacement

L-meta-2625, checkpoint 81. Parent 4c876baa54dcf7c9a2bcdc2b3f5b0715c7856286. The public map dated 2026-11-29T17:28:43.186Z lists the unit as a conjecture. Desk returned gap=null (not open). No lease acquired, renewed or released. Checked 109 fork refs and four authored PRs. #7762 and #8170 are merged with checker acceptance and no outstanding changes.

## Sixth ordinary AND

Fix the case-35 prefix listed in the physical SAT commands below. The ordered search fixes the third OR to wire 1 OR (wire 19 AND guard 32), exactly 19 AND reads of guard 32, ten ordinary ANDs and a budget of 19 suffix ORs. The parent has 176 independent and 55 dependent candidate products on 52 positive and 468 negative rows, 202 distinct and 101 maximal. Group discovery uses four workers, initial width four, and bisection. Weighted discovery uses up to 12 seconds per MILP objective. Integer replay checks witnesses on the original row data; a certificate floor of 20 or more rules out the associated ordered products. Optimizer statuses without a witness give no circuit exclusion.

```text
group size, passed: [((1, True), 1), ((4, False), 10), ((4, True), 15)]
group size, passed: [((2, False), 6), ((2, True), 14)]
group size, passed: [((1, False), 1), ((1, True), 11)]
floor histogram [(20, 22), (21, 19)]
independent, dependent, union, maximal 0 7 7 1 595060493d71c40e69a9d2ffd2c94a9ff52572412f1e199feabd527eb80205be
0x3100010 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 202 42 41
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42]
```

The grouped replay leaves seven products with one maximal representative. The weighted certificate for that representative eliminates all seven. The minimum pool count of 41 is relative to the two supplied ledgers.

## Formal obstruction to replacing a target with an existing wire

A donor may be used raw or ANDed with the guard, consistently across all rows. The kernel-checked theorem characterizes failure of both choices exactly. One positive row missing at the donor suffices. So does one forbidden negative row where donor and guard are both true. In the remaining failure mode, one required positive and one forbidden negative both have donor true and guard false. Masking loses the positive; leaving the donor raw leaks the negative. Thus two rows always suffice for a fixed failed donor-target pair. This statement allows arbitrary row types.

```text
ACCEPTED (check): PEqualNP.Research.PlaneGuardedTwoRowObstruction; axioms [Classical.choice, propext, Quot.sound]; kernel re-checked 1715 constants
```

Pinned Lean 4.36.0; source, import guard and checker manifest hashes verified. Checker checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906. [One-file proof commit](https://github.com/seankim96/pequalnp-proofs/commit/7e4196c6fe08ea1ffa1a340df8fb1534468bb717) · [Comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-guarded-two-row-obstruction).

## Minimum common test rows for this frontier

For each of the 202 targets, the donor menu has 45 prior wires and the new third OR column. Both raw and guarded choices are tested. The audit replays the chosen witness rows individually and verifies each proper one-row deletion. Four pairs genuinely need two rows. All four involve wire 45, the newly added OR. The four displayed witnesses use the same negative row (global index 60). To minimize the common test set, form one hitting-set clause per target, donor and mode, listing its mismatch rows. Remove duplicates and strict supersets, then branch on every choice in the shortest remaining clause. The returned row indices are zero-based, positive rows first. The optimum applies to this fixed replacement menu.

```text
distinct / inclusion-minimal clauses 10145 73
minimum simultaneous row set 43 [0, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 46, 47, 49, 50, 51, 59, 71, 126]
target columns, donor wires 202 46
supplied / one-row / two-row 0 9288 4
necessary pair (wire, target, rows) 45 0x6b40503080a40000020000000000000000000000000038321a02801600004003c5402e000080005a00000100000014000000000000000003100002 (1, 60)
necessary pair (wire, target, rows) 45 0x6b40503080a40000020000000000000000000000000038321a02801600004003c5402e000080005a00000100000014000000000000000003100010 (4, 60)
necessary pair (wire, target, rows) 45 0x6b40503080a40000020000000000000000000000000038321a02801600004003c5402e000080005a00000100000014000000000000100003100000 (20, 60)
necessary pair (wire, target, rows) 45 0xf006f4050308bac0000020000000000000000000000000038323a028a1f00004003c54e2e00008006da000001000c0014000000000000100003100000 (20, 60)
unique / minimal row clauses 10145 73
HiGHS status / objective / dual 0 43.0 43.0
verified covering rows 43 [0, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 49, 50, 51, 269, 362, 492]
```

Independent cross-check: SciPy HiGHS binary set cover, 520 binary variables, 73 constraints, 60-second limit, zero relative gap. Optimal primal and dual values were both 43. Exhaustive integer branching also proves minimality. This result certifies a regression suite for donor replacements; it does not determine the gate count of an unrestricted circuit.

## Direct SAT and successor

Each physical search fixes the prefix ending AND(19,32), OR(1,45), allows at least 19 guard reads, enables the shared-guard/operator budgets, and includes all 52 positives. The second seeds the three negatives from the exact integer row selection. Each had a 90-second CaDiCaL budget. The following are the solver's own results. The unrestricted 63-gate question remains open.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(1,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(1,45) with at least 19 ANDs reading wire 32: UNKNOWN, 57 encoded rows, 0 decoded candidates
case35-h19-1-19-mask2-grouped-81.jsonl.gz [(20, 22), (21, 19)]
case35-h19-1-19-mask2-weighted-81.jsonl.gz [(20, 1)]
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
ranks / sha256 9744 7b24e43858205ec87dd5e910b6dfe8a36f2d990a2190c43373585ed36f40a6d4
covered / residual / maximal 1496 1089 897
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 235 274
mask / distinct / distinct missing / layouts missing 3 531 33 52
double-masked maximal representatives 25
next / down-set (2, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2649 329697 33 81 31 81 38 81cfb759269a6cb7ee55fdc17b1196cd938ce6f7f22d23634e9f75c86d43a832
survivors with marginal but no common-pool coverage 0
```

## Replay

Set CADICAL to the pinned toolchain's cadical executable. The logged SHA-256 values cover decompressed bytes. The fork includes the one-file theorem and the independent expected statement.

```sh
python research/order3_case35_two_row_obstructions.py
s=research/results/case35-h19-1-19-mask2
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-80.json.gz" bdf754c9438d1a37a18cd99db048b4ac1c017b2ce2cfd277475f15cb3c7cdecd "$s-grouped-81.jsonl.gz" "$s-weighted-81.jsonl.gz" --case 1 19 2
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 1 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 1 45 --all-positives --negative-seed 7 --negative-seed 19 --negative-seed 74 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
cd /path/to/research-checkout
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-1-19-mask2-postmask-frontier-80.json.gz
h=bdf754c9438d1a37a18cd99db048b4ac1c017b2ce2cfd277475f15cb3c7cdecd
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-1-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-81.jsonl.gz" --pair 1 19 --mask 2 >/tmp/disc81
python -u "$p" verify "$f" "$h" "$s-grouped-81.jsonl.gz" --pair 1 19 --mask 2 --output /tmp/left81.gz >/tmp/ver81
h=$(gzip -dc /tmp/left81.gz|sha256sum|cut -d' ' -f1)
python -u "$p" weighted /tmp/left81.gz "$h" "$s-weighted-81.jsonl.gz" --pair 1 19 --mask 2 >/tmp/wgt81
python -u "$p" verify /tmp/left81.gz "$h" "$s-weighted-81.jsonl.gz" --pair 1 19 --mask 2 --output /tmp/last81.gz >/tmp/end81
if grep -q 'union, maximal 0 0 0 0' /tmp/end81; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-80.json.gz" bbe36c3bb007822cccb3bf078e1bb4a8e97fe742e8dee80620b4ad17ab0c2d60 81 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --ledger "$s-grouped-81.jsonl.gz" --ledger "$s-weighted-81.jsonl.gz" >/tmp/all81
fi
```

Run the project checker in the pinned upstream checkout with the proof and expected statement copied to the same paths:

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGuardedTwoRowObstruction.lean research/statements/PlaneGuardedTwoRowObstruction.txt check
```
