# L-meta-2625 · checkpoint 85 · OR(5, AND(19,32))

Resume from research commit 0c43a2ce86af91e989ff069e37bb3f6d30d65385. The project map at 2026-11-29T21:29:18.454Z marks L-meta-2625 conjectural. The targeted desk returned no available lease. This session held no lease. The fork showed 113 branches, and upstream PRs #7762 and #8170 are merged with checker acceptance and no actionable reviews. The unrestricted 63-gate question remains open.

## Restricted sixth-AND search

Fix the ordered prefix below, exactly 19 ANDs reading guard wire 32, ten ordinary ANDs and at most 19 suffix ORs. The 52 positive and 468 negative inputs give 308 independent and 47 dependent products, with 337 distinct products and 144 maximal ones. Replay used the authenticated parent frontier, four workers, initial group width four with bisection, and a 12-second cap per weighted MILP objective when needed. Only independently replayed integer certificates are counted. Ordered branch verdict: all 337 excluded.

```text
group size, passed: [((4, False), 20), ((4, True), 16)]
group size, passed: [((2, False), 13), ((2, True), 27)]
group size, passed: [((1, True), 26)]
floor histogram [(20, 38), (21, 31)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544

floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 337 69 67
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]
```

The grouped ledger has 69 verified entries. Among those entries, a smallest subcover uses 67 to cover all 337 products. All floors are either 20 or 21, so every product exceeds the suffix budget of 19. No weighted fallback was needed.

## Minimum input suite and a critical family of 55 physical comparisons

Compare each of 337 targets against 46 donor wires, both directly and masked by wire 32. A distinguishing row either loses a required positive or gains a forbidden negative. Among 31,004 comparisons there are 17,066 distinct mismatch masks and 87 inclusion-minimal masks. The replay regenerates these masks and checks them against the literal Lean theorem. The pinned Lean 4.36.0 kernel proves the optimum for the 87 masks over all subsets of the 520 row indices. A 47-row witness suffices. Forty-one distinct singleton rows are forced. A further 14 masks induce 15 maximal residual row profiles. The kernel verifies the translation to profiles and exhausts budgets up to five, forcing six more rows.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskFiveProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
```

The Python audit independently reconstructs a subfamily of just 55 physical comparisons on 55 targets and eight donor wires. This subfamily already needs 47 rows. For every single comparison removed, the adjacent JSON gives a 46-row witness which hits precisely the other 54. No 45 rows can suffice after deletion: adding a row for the deleted comparison would give a 46-row solution of the full subfamily. This establishes inclusion-minimality, without asserting minimum cardinality among all critical families. The Lean theorem concerns the literal masks; the physical mapping and deletion witnesses were replayed in Python.

Optimal row suites for the full set number 12,223. Inclusion-exclusion and a second count by negative-row profile give 12,053 of composition 44 positive + 3 negative, and 170 of composition 45 + 2. Independent HiGHS hitting-set MILP (60 seconds maximum, gap zero) returned primal and dual 47. The LP relaxation has exact optimum 455/10, certified by an equal-valued primal and dual with integer-scaled weights; its rounded lower bound is only 46.

```text
deletion-critical physical comparisons / minimum 55 47
targets / wires / comparisons / distinct / minimal 337 46 31004 17066 87
minimum and selected row indices 47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 53, 56]
forced positives / minimum for pure positive and pure negative clauses 41 44 2
positives / negatives / extendible positive sets / suites 44 3 2 12053
positives / negatives / extendible positive sets / suites 45 2 2 170
10 455
primal {0: 10, 1: 10, 2: 10, 3: 10, 4: 10, 5: 10, 6: 10, 7: 10, 8: 10, 9: 10, 10: 5, 11: 10, 12: 10, 13: 10, 14: 10, 15: 10, 16: 10, 17: 10, 18: 5, 20: 10, 21: 5, 22: 10, 23: 10, 24: 5, 28: 10, 30: 10, 31: 10, 32: 10, 33: 10, 34: 10, 35: 10, 36: 5, 37: 10, 38: 10, 39: 10, 40: 10, 41: 10, 42: 10, 43: 10, 44: 10, 46: 10, 47: 10, 48: 10, 49: 10, 50: 10, 51: 10, 53: 10, 88: 5, 172: 5}
dual {0: 10, 1: 10, 2: 10, 3: 10, 4: 10, 5: 10, 6: 10, 7: 10, 8: 10, 9: 10, 10: 10, 11: 10, 12: 10, 13: 10, 14: 10, 15: 10, 16: 10, 17: 10, 18: 10, 19: 10, 20: 10, 21: 10, 22: 10, 23: 10, 24: 10, 25: 10, 26: 10, 27: 10, 28: 10, 29: 10, 30: 10, 31: 10, 32: 10, 33: 10, 34: 10, 35: 10, 36: 10, 37: 10, 38: 10, 39: 10, 40: 10, 42: 10, 43: 1, 45: 3, 48: 1, 49: 10, 51: 4, 56: 2, 60: 2, 64: 4, 70: 2, 78: 2, 82: 2, 85: 2}
```

The project checker checkout is b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906. The pinned toolchain, verifier and checker matched upstream d9fe99f04bb66957448e932ce0fd3d983c852b36. The theorem's import and source guards and the verifier manifest were checked. [One-file proof](https://github.com/seankim96/pequalnp-proofs/commit/b829ce2cddcf253253a16e17f27aa9c674dad02b).

## Direct SAT and next search

Physical prefix ending AND(19,32), OR(5,45). Both CaDiCaL runs used at least 19 guard reads, all positives, operator bounds, shared guard budget and 90 seconds. The second seeded the two negatives of one optimum 47-row suite. Each timed out with UNKNOWN, so neither proves UNSAT.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(5,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(5,45) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
case35-h19-5-19-mask2-grouped-85.jsonl.gz [(20, 38), (21, 31)]
case35-h19-5-19-mask2-weighted-85.jsonl.gz []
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
ranks / sha256 9918 c5f799956abbadbff91fed7db279e243b264ffe83b1d51fe7c7cfc46ade0e1e2
covered / residual / maximal 1508 1077 893
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 223 262
mask / distinct / distinct missing / layouts missing 3 531 30 49
double-masked maximal representatives 24
next / down-set (6, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2648 329538 43 90 40 90 32 4977a51143d06df5453762caba28a76afb5fc92eab0dd2141dac60fc546cdd96
survivors with marginal but no common-pool coverage 0
```

## Reproduction

Run from the fork research checkout, using CADICAL from the pinned toolchain. Hashes refer to decompressed archives.

```sh
python research/order3_case35_mask_three_profile_minimum.py --wire 5 --critical research/results/case35-h19-5-19-mask2-critical-85.json
s=research/results/case35-h19-5-19-mask2
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-84.json.gz" 8a1c1ff7ab8acdf70358cb3a5a727a95c0a0dd19799dfd470ac232c0df84abda "$s-grouped-85.jsonl.gz" "$s-weighted-85.jsonl.gz" --case 5 19 2
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 5 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 5 45 --all-positives --negative-seed 1 --negative-seed 4 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
# research checkout root
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-5-19-mask2-postmask-frontier-84.json.gz
h=8a1c1ff7ab8acdf70358cb3a5a727a95c0a0dd19799dfd470ac232c0df84abda
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-5-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-85.jsonl.gz" --pair 5 19 --mask 2 >/tmp/disc85
python -u "$p" verify "$f" "$h" "$s-grouped-85.jsonl.gz" --pair 5 19 --mask 2 --output /tmp/left85.gz >/tmp/ver85
h=$(gzip -dc /tmp/left85.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left85.gz "$h" "$s-weighted-85.jsonl.gz" --pair 5 19 --mask 2 >/tmp/wgt85
python -u "$p" verify /tmp/left85.gz "$h" "$s-weighted-85.jsonl.gz" --pair 5 19 --mask 2 --output /tmp/last85.gz >/tmp/end85
if grep -q 'union, maximal 0 0 0 0' /tmp/end85; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-84.json.gz" 172ac034027d8f5ef6ee592745411e6438eddc11f73073fc4763fa03287ff578 85 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --ledger "$s-grouped-85.jsonl.gz" --ledger "$s-weighted-85.jsonl.gz" >/tmp/all85
fi
```

In the pinned checker checkout, with theorem and statement copied:

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskFiveProfileMinimum.lean research/statements/PlaneCase35MaskFiveProfileMinimum.txt check
```
