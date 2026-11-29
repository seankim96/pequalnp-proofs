# L-meta-2625 · checkpoint 84 · guarded OR(4,19)

The ordered case-35 branch with third OR column `wire 4 OR (wire 19 AND wire 32)` has no survivors under its 19-OR suffix budget. Separately, an optimal input suite for testing its direct donor replacements has exactly 43 rows. The unrestricted 63-gate question remains open. The public map at 2026-11-29T20:20:48.902Z listed the assignment as a conjecture. The targeted desk returned gap null (not open). This session held no lease. The four authored upstream PRs and 112 fork branch refs were checked. PRs #7762 and #8170 were merged with no actionable changes.

## Ordered search

Parent research commit `2d84e18d93ea31f299c0ae11691deb34775be113`. Fix the ordered prefix below, exactly 19 ANDs reading guard wire 32, ten ordinary ANDs and a suffix OR budget of 19. Use the 52 positive and 468 negative boundary inputs. The inherited sixth-ordinary-AND frontier contains 242 independent products and 30 dependent products, 264 distinct and 113 inclusion-maximal. Group width four, four workers and recursive bisection produced 56 integer certificates. Replaying them gives floors of 20 or 21 and excludes all 264 products. Of this particular ledger, 53 certificates suffice and are necessary to cover that frontier. Weighted fallback was configured for 12 seconds per objective and had zero remaining products to process.

```text
group size, passed: [((1, True), 1), ((4, False), 17), ((4, True), 11)]
group size, passed: [((2, False), 10), ((2, True), 24)]
group size, passed: [((1, True), 20)]
floor histogram [(20, 36), (21, 20)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 264 56 53
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56]
```

## Exact replacement-test minimum

Test each target against each of the 46 donor wires, both raw and AND-masked by wire 32. A row distinguishes a replacement if it loses a required positive or introduces a forbidden negative. Regenerating the 24,288 comparisons gives 13,793 distinct mismatch masks and 90 inclusion-minimal masks. The replay authenticates the parent frontier and checks the 90 masks against the Lean statement.

The one-file theorem quantifies over all finite subsets of the 520 row indices. It gives an explicit size-43 set that hits every one of the 90 masks and proves that any hitting set has at least 43 rows. The kernel verifies the 37 forced singleton rows. Of the 53 residual constraints, a subset of eight suffices for the lower bound. These eight induce 16 distinct row profiles and 11 maximal ones. The proof maps every row to a dominating maximal profile. Completeness of a bounded search, followed by kernel evaluation at depth five, rules out any five-profile cover. Thus at least six further rows are necessary.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskFourProfileMinimum; axioms [Quot.sound, propext, Classical.choice]; kernel re-checked 1730 constants
```

An initial proof translating all 53 residual constraints compiled, but the verifier exited 137 with no verdict. The accepted proof uses only the eight constraints above. Pinned Lean 4.36.0, official check mode, source/import guard, and hashes for all 87 definition modules and the theorem source verified (source SHA-256 70dd84abe2a7355d9f740a238e73cb631c46d23eb30d075c4af128dcb1f075a2). Checker checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906; pinned toolchain and checker inputs compared against upstream 6627251a6c886a40791c61e110a478afb0a85415. [One-file theorem](https://github.com/seankim96/pequalnp-proofs/commit/2ad19ef43333474c3358042eec68bd1388727a3c) · [Comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-mask-four-profile-minimum).

## Short independent certificate using physical comparisons

The adjacent physical-dual JSON gives 45 actual comparisons using 43 distinct targets and six donor wires. A tuple specifies a zero-based index in the numerically sorted frontier, donor wire, guard flag and positive integer weight. Their weights total 85. For each of the 520 input rows the replay computes the physical mismatches and checks its total weight is at most two. Thus 42 rows cover weight at most 84. This short certificate alone proves the lower half of the 43-row test minimum for the enumerated donor comparisons. An explicit 43-row suite hits all 24,288. These truth-table operations and the correspondence to the literal Lean masks were checked in Python.

An independent binary hitting-set MILP, 60-second limit and relative gap zero, returned optimum and dual bound 43. The LP relaxation has optimum 85/2. Integer-scaled primal and dual vectors below were checked on all 90 constraints and 520 rows. Enumerating the possible positive row sets and counting their negative completions by inclusion-exclusion and independently by profile dynamic programming gives 26,488 optimum suites, split between 40+3 and 41+2.

```text
physical dual comparisons / total weight / maximum row load 45 85 2
targets / wires / comparisons / distinct / minimal 264 46 24288 13793 90
minimum and selected row indices 43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 23, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 51, 55, 61, 121]
forced positives / minimum for pure positive and pure negative clauses 37 40 2
positives / negatives / extendible positive sets / suites 40 3 1 26418
positives / negatives / extendible positive sets / suites 41 2 1 70
unique / minimal row clauses 13793 90
HiGHS status / objective / dual 0 43.0 43.0
verified covering rows 43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 51, 269, 490]
2 85
primal {0: 2, 1: 2, 2: 2, 3: 2, 4: 2, 5: 2, 6: 2, 7: 2, 9: 2, 10: 2, 11: 2, 12: 2, 15: 2, 16: 2, 17: 2, 18: 2, 20: 2, 21: 2, 22: 2, 23: 2, 28: 2, 30: 2, 31: 2, 32: 2, 33: 2, 34: 2, 35: 2, 36: 2, 37: 2, 38: 2, 39: 2, 40: 2, 41: 2, 42: 2, 43: 2, 44: 2, 46: 2, 47: 2, 48: 2, 51: 2, 61: 2, 127: 1, 140: 1, 302: 1}
dual {0: 2, 1: 2, 2: 2, 3: 2, 4: 2, 5: 2, 6: 2, 7: 2, 8: 2, 9: 2, 10: 2, 11: 2, 12: 2, 13: 2, 14: 2, 15: 2, 16: 2, 17: 2, 18: 2, 19: 2, 20: 2, 21: 2, 22: 2, 23: 2, 24: 2, 25: 2, 26: 2, 27: 2, 28: 2, 29: 2, 30: 2, 31: 2, 32: 2, 33: 2, 34: 2, 35: 2, 36: 2, 42: 1, 43: 2, 45: 2, 54: 2, 64: 1, 65: 1, 72: 1, 80: 1}
```

## Physical-prefix SAT and handoff

Two direct CaDiCaL searches on the exact physical prefix ending in AND(19,32), OR(4,45) used all positives, operator and shared-guard bounds and at least 19 guard reads. The first seeded negative-family rows 1,2,39,317,434; the second seeded 3,9,69 (global rows 55,61,121). At 90 seconds each, both returned UNKNOWN. No claim of UNSAT follows from either run. The integer certificate replay above is specific to the ordered search.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(4,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(4,45) with at least 19 ANDs reading wire 32: UNKNOWN, 57 encoded rows, 0 decoded candidates
case35-h19-4-19-mask2-grouped-84.jsonl.gz [(20, 36), (21, 20)]
case35-h19-4-19-mask2-weighted-84.jsonl.gz []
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
ranks / sha256 9849 172ac034027d8f5ef6ee592745411e6438eddc11f73073fc4763fa03287ff578
covered / residual / maximal 1505 1080 894
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 226 265
mask / distinct / distinct missing / layouts missing 3 531 30 49
double-masked maximal representatives 24
next / down-set (5, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342337 127 308 47 337 144 8a1c1ff7ab8acdf70358cb3a5a727a95c0a0dd19799dfd470ac232c0df84abda
survivors with marginal but no common-pool coverage 0
```

## Reproduction

Run from the research checkout. Hashes for gzip inputs apply to uncompressed bytes. Set CADICAL to the executable from the pinned toolchain.

```sh
s=research/results/case35-h19-4-19-mask2
python research/order3_case35_mask_three_profile_minimum.py --wire 4 --dual "$s-physical-dual-84.json"
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-83.json.gz" c9151dc45a470b299727e29a518e365d44ddfb238333b21b371939807fbf5435 "$s-grouped-84.jsonl.gz" "$s-weighted-84.jsonl.gz" --case 4 19 2
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 4 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 4 45 --all-positives --negative-seed 3 --negative-seed 9 --negative-seed 69 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
# research checkout root
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-4-19-mask2-postmask-frontier-83.json.gz
h=c9151dc45a470b299727e29a518e365d44ddfb238333b21b371939807fbf5435
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-4-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-84.jsonl.gz" --pair 4 19 --mask 2 >/tmp/disc84
python -u "$p" verify "$f" "$h" "$s-grouped-84.jsonl.gz" --pair 4 19 --mask 2 --output /tmp/left84.gz >/tmp/ver84
h=$(gzip -dc /tmp/left84.gz|sha256sum|cut -d' ' -f1)
python -u "$p" weighted /tmp/left84.gz "$h" "$s-weighted-84.jsonl.gz" --pair 4 19 --mask 2 >/tmp/wgt84
python -u "$p" verify /tmp/left84.gz "$h" "$s-weighted-84.jsonl.gz" --pair 4 19 --mask 2 --output /tmp/last84.gz >/tmp/end84
if grep -q 'union, maximal 0 0 0 0' /tmp/end84; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-83.json.gz" 68cea8d1e5a92a88782c885958caffdd2e5e30f92198fb304bbd302d81ab0c6b 84 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --ledger "$s-grouped-84.jsonl.gz" --ledger "$s-weighted-84.jsonl.gz" >/tmp/all84
fi
```

Copy the theorem and expected statement to the pinned upstream checkout, then run:

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskFourProfileMinimum.lean research/statements/PlaneCase35MaskFourProfileMinimum.txt check
```
