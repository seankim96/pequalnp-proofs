# Case 35, OR(3, AND(19,32)) and the 42-row replacement test

L-meta-2625, checkpoint 83. Parent f6fccdb8475abafeea111b25d92a37ce34843d6f. The public map at 2026-11-29T19:20:22.318Z listed the assignment as a conjecture. The targeted desk returned gap null (not open); no lease acquired, renewed or released. The fork had 111 branch refs; reviewed the four authored upstream PRs. #7762 and #8170 are merged with checker acceptance and no outstanding requests.

## Ordered circuit branch

Fix case 35 and the operations in the physical SAT command below. The ordered search fixes the third OR column to wire 3 OR (wire 19 AND guard wire 32), exactly 19 ANDs reading that guard, ten ordinary ANDs, and a suffix OR budget of 19. Across the 52 positive and 468 negative boundary rows, the parent frontier of the sixth ordinary AND contains 190 independent products and 45 dependent products, 210 distinct and 98 maximal. Initial grouping used four workers, width four and recursive bisection. The 33 integer certificates in the grouped ledger eliminate all but 13 products with one maximal representative. The weighted search (12 seconds per HiGHS objective) yielded one floor-20 witness for this representative. Every product is now covered by a checked floor of 20 or higher. Exact minimum subcover of these two ledgers is 32.

```text
group size, passed: [((2, True), 1), ((4, False), 7), ((4, True), 17)]
group size, passed: [((2, False), 2), ((2, True), 12)]
group size, passed: [((1, False), 1), ((1, True), 3)]
floor histogram [(20, 16), (21, 17)]
independent, dependent, union, maximal 0 13 13 1 834e4121b36b9e6e2c27ee134eaf5e460fe0cc4ae60059603c6844ce2e24ba53
0x13001000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 210 34 32
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34]
```

## Kernel-checked minimum of 42

For each of 210 targets and 46 prefix wires, reject both the raw and guard-masked replacement separately. A comparison must be rejected on at least one missing required positive or one forbidden negative. Computing all 19,320 mismatch masks, deduplicating and deleting strict supersets yields 79 inclusion-minimal sets of rows. The supplied Python replay regenerates those 79 sets from the authenticated frontier and compares them to the theorem's literal argument.

The theorem concerns all subsets of the 520 row positions and these 79 masks. An explicit 42-row cover proves existence. For necessity the kernel checks that 35 singleton clauses force 35 distinct rows. After those constraints are removed, a residual row profile records which remaining constraints an input can satisfy. Every profile can be replaced by a dominating maximal profile, using at most one of 22 types. In the Lean proof an explicit map from each of the 520 indices to a type and a translation from original masks to compressed requirements are checked exhaustively on the relevant rows. Thus any raw solution induces a solution of the compressed requirements with at most as many types as unforced rows. A bounded search branches on the first unsatisfied requirement. Its completeness is proved by deleting a chosen row and inducting on the remaining budget; kernel evaluation rules out any cover of size six. At least 35 + 7 rows are necessary.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskThreeProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
```

Pinned Lean 4.36.0, official check mode, verified source, imports and manifest hashes. Checker checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906. Toolchain, Lake configuration and verifier files unchanged at upstream e1822c6eb54667cd38c1cef3280511c254c07657. [One-file proof](https://github.com/seankim96/pequalnp-proofs/commit/8b81ed66fe48abef5075b6fa728240dd91325cef) · [Comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-mask-three-profile-minimum).

## Independent finite checks

The pure positive clauses alone require 39 positives; pure negatives require two negatives. Every optimal suite therefore has either 39 positives and three negatives, or 40 positives and two negatives. Enumerate the unforced positive choices, then count negative completions by inclusion-exclusion. Independent dynamic programming by equal negative row profiles confirms both counts. There are 30,753 minimum suites, counted as sets of distinct global row indices. This enumeration is external to the Lean proof.

```text
targets / wires / comparisons / distinct / minimal 210 46 19320 10289 79
minimum and selected row indices 42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 51, 93, 233]
forced positives / minimum for pure positive and pure negative clauses 35 39 2
positives / negatives / extendible positive sets / suites 39 3 3 30687
positives / negatives / extendible positive sets / suites 40 2 2 66
unique / minimal row clauses 10289 79
HiGHS status / objective / dual 0 42.0 42.0
verified covering rows 42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 21, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 51, 75, 268, 332]
```

The independent MILP used 520 binary variables, 79 hitting constraints, a 60-second time limit and zero relative gap. The unweighted LP relaxation has exact optimum 163/4, so even perfect optimization of that relaxation alone would give only the rounded lower bound 41. The certificates below have integer weights scaled by 4. Primal keys are row positions; dual keys are zero-based positions in the list of 79 masks. Each mask receives at least four primal units, every row loads at most four dual units, all weights are nonnegative, and each side totals 163. These inequalities were checked with integer arithmetic after HiGHS optimization (60-second limit).

```text
4 163
primal {0: 4, 1: 4, 2: 2, 3: 4, 4: 4, 5: 4, 6: 4, 7: 4, 8: 4, 10: 4, 11: 4, 12: 2, 13: 4, 14: 4, 15: 4, 16: 4, 17: 4, 18: 4, 21: 4, 24: 2, 25: 2, 28: 4, 30: 4, 31: 4, 32: 4, 33: 4, 34: 4, 35: 4, 36: 4, 37: 4, 38: 4, 39: 4, 40: 4, 42: 4, 43: 4, 44: 4, 46: 4, 47: 4, 48: 4, 49: 2, 51: 4, 73: 1, 141: 1, 230: 1, 233: 4, 249: 1, 421: 1}
dual {0: 4, 1: 4, 2: 4, 3: 4, 4: 4, 5: 4, 6: 4, 7: 4, 8: 4, 9: 4, 10: 4, 11: 4, 12: 4, 13: 4, 14: 4, 15: 4, 16: 4, 17: 4, 18: 4, 19: 4, 20: 4, 21: 4, 22: 4, 23: 4, 24: 4, 25: 4, 26: 4, 27: 4, 28: 4, 29: 4, 30: 4, 31: 4, 32: 4, 33: 4, 34: 4, 35: 3, 39: 4, 41: 1, 42: 1, 43: 2, 46: 2, 54: 4, 58: 2, 62: 2, 67: 2}
```

## Direct physical search and next frontier

For the physical prefix ending AND(19,32), OR(3,45), both CaDiCaL runs allowed at least 19 guard reads, enabled operator and shared-guard bounds, and used all positives. The second run seeded negative-family rows 41 and 181 from the independent 42-row optimum. Each used a 90-second budget. Both returned UNKNOWN. The unrestricted 63-gate circuit lower bound remains open.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(3,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(3,45) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
case35-h19-3-19-mask2-grouped-83.jsonl.gz [(20, 16), (21, 17)]
case35-h19-3-19-mask2-weighted-83.jsonl.gz [(20, 1)]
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
ranks / sha256 9793 68cea8d1e5a92a88782c885958caffdd2e5e30f92198fb304bbd302d81ab0c6b
covered / residual / maximal 1502 1083 895
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 229 268
mask / distinct / distinct missing / layouts missing 3 531 30 49
double-masked maximal representatives 24
next / down-set (4, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342337 94 242 30 264 113 c9151dc45a470b299727e29a518e365d44ddfb238333b21b371939807fbf5435
survivors with marginal but no common-pool coverage 0
```

## Reproduction

The frontier hashes below refer to decompressed bytes. Set CADICAL to the pinned toolchain's cadical executable.

```sh
python research/order3_case35_mask_three_profile_minimum.py
s=research/results/case35-h19-3-19-mask2
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-82.json.gz" 1cf59ff137d029a15d9add186aaabc54c99fc442936d9a9725b4ed5b8b3a7892 "$s-grouped-83.jsonl.gz" "$s-weighted-83.jsonl.gz" --case 3 19 2
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 3 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 3 45 --all-positives --negative-seed 41 --negative-seed 181 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
cd /path/to/research-checkout
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-3-19-mask2-postmask-frontier-82.json.gz
h=1cf59ff137d029a15d9add186aaabc54c99fc442936d9a9725b4ed5b8b3a7892
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-3-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-83.jsonl.gz" --pair 3 19 --mask 2 >/tmp/disc83
python -u "$p" verify "$f" "$h" "$s-grouped-83.jsonl.gz" --pair 3 19 --mask 2 --output /tmp/left83.gz >/tmp/ver83
h=$(gzip -dc /tmp/left83.gz|sha256sum|cut -d' ' -f1)
python -u "$p" weighted /tmp/left83.gz "$h" "$s-weighted-83.jsonl.gz" --pair 3 19 --mask 2 >/tmp/wgt83
python -u "$p" verify /tmp/left83.gz "$h" "$s-weighted-83.jsonl.gz" --pair 3 19 --mask 2 --output /tmp/last83.gz >/tmp/end83
if grep -q 'union, maximal 0 0 0 0' /tmp/end83; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-82.json.gz" b520a11d1d0d7fc29ecf2151bc8275c50a3093c37c229b263cc11c070091cbd3 83 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --ledger "$s-grouped-83.jsonl.gz" --ledger "$s-weighted-83.jsonl.gz" >/tmp/all83
fi
```

For the kernel judgement, copy the module and expected statement into the pinned upstream checkout and run:

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskThreeProfileMinimum.lean research/statements/PlaneCase35MaskThreeProfileMinimum.txt check
```
