# L-meta-2625 · checkpoint 86 · OR(6, AND(19,32))

Parent research commit 063e44ff3c0019d3ffa5dbdd9274293c0c31bb56. The public project map at 2026-11-29T22:17:44.714Z showed the assignment as conjectural. The targeted desk returned gap null, 5,630 submissions waiting for checks, and retry_after_s 1200. No lease acquired, renewed or released. Reviewed 114 fork branches and four authored PRs. #7762 and #8170 are merged with checker acceptance and no actionable feedback. The unrestricted 63-gate question remains open.

## Sixth ordinary AND under the specified prefix

Fix case 35 and the ordered physical prefix given below, with third OR column wire 6 OR (wire 19 AND wire 32), exactly 19 guard-reading ANDs, ten ordinary ANDs, and a suffix OR budget of 19. On 52 positive and 468 negative boundary inputs, the parent frontier contained 90 independent and 40 dependent products (90 distinct, 32 maximal). Group discovery used four workers, width four and recursive bisection. Replaying eleven integer certificates gives eight floors of 20 and three of 21, excluding all 90 products. Every certificate from this ledger is necessary for covering that frontier. The weighted fallback (12 seconds per objective) had no remaining product to process.

```text
group size, passed: [((4, False), 3), ((4, True), 5)]
group size, passed: [((2, True), 6)]
floor histogram [(20, 8), (21, 3)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 90 11 11
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
```

## An exact 32-row test and its smallest equally demanding comparison family

Each of 90 targets is tested against each of 46 donor wires, raw or AND-masked by wire 32. A mismatch is a required positive that the donor loses, or a forbidden negative that it introduces. The Python replay recovers 8,280 physical comparisons, 4,356 distinct mismatch masks and 50 inclusion-minimal masks. Lean proves that exactly 32 out of the 520 input rows suffice for those 50 literal masks. A witness gives the upper bound. For the lower bound, 28 singleton masks force 28 rows, and seven further constraints require four more; the kernel verifies a translation to seven maximal residual row profiles and a complete bounded search.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskSixProfileMinimum; axioms [Quot.sound, propext, Classical.choice]; kernel re-checked 1730 constants
```

Pinned Lean 4.36.0, official check mode. Checked source and imports and verified the manifest against all 87 definition sources and the theorem source. Checker checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906, with the same checker, verifier, manifest and toolchain as upstream 44e5d1392388edad7b74349d9867f041c9a377b0. [One-file proof](https://github.com/seankim96/pequalnp-proofs/commit/16476ec91f7253dd5624efd13b059ada283b1bcf).

**The minimum number of physical comparisons that still require 32 rows is 34.** This stronger comparison-family result was checked by exact Python enumeration; the Lean theorem above proves the 32-row minimum for the literal list.

* Sufficiency: the critical JSON selects 34 actual comparisons on 32 targets and five donor wires. An exact hitting-set search shows that these still require 32 rows. The supplied deletion witnesses use 31 rows each and miss exactly one specified comparison within the chosen family.
* Necessity: the core-bound JSON gives 44 sets of at most 31 rows. For each such set, compute the indices of the minimal masks that it misses. Every subfamily requiring 32 rows must contain a missed comparison for every witness. Solving the resulting hitting-set problem requires at least 34 indices. This also bounds arbitrary physical comparison families: replace each mismatch mask by a contained inclusion-minimal mask. Replacement can only make hitting harder and never increases the number of comparisons.
* Enumeration: 28 singleton blockers force their corresponding mask indices. Enumerating six additional indices and screening the 44 blockers leaves 278 candidate families. Exact replay of those candidates finds 33 distinct optimal families among the 50 inclusion-minimal masks. This last count uses mask identities; repeated physical realizations can represent the same mask. The certificate discovery loop was allotted 100 seconds and ended on matching bounds.

The 1,584 optimum row suites for the full family were counted by positive subsets and two independent methods for negative completions. An independent binary MILP (60-second budget, zero relative gap) reports optimum 32. The linear relaxation has optimum 94/3; primal and dual certificates below were replayed using integer arithmetic.

```text
deletion-critical physical comparisons / minimum 34 32
distinct blockers / minimum comparisons preserving row minimum 44 34
mandatory mask indices / candidates after blockers / optimum minimal-mask families 28 278 33
targets / wires / comparisons / distinct / minimal 90 46 8280 4356 50
minimum and selected row indices 32 [0, 1, 2, 3, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 46, 47, 51, 52]
forced positives / minimum for pure positive and pure negative clauses 28 30 1
positives / negatives / extendible positive sets / suites 30 2 1 1485
positives / negatives / extendible positive sets / suites 31 1 1 99
3 94
primal {0: 3, 1: 3, 2: 3, 3: 3, 8: 1, 10: 3, 11: 3, 12: 3, 13: 3, 14: 2, 15: 3, 17: 3, 18: 3, 20: 3, 21: 3, 22: 2, 24: 1, 28: 3, 30: 3, 31: 3, 32: 3, 33: 3, 34: 3, 35: 3, 36: 3, 37: 3, 38: 3, 39: 3, 42: 3, 46: 3, 47: 3, 49: 1, 51: 3, 55: 2, 69: 1}
dual {0: 3, 1: 3, 2: 3, 3: 3, 4: 3, 5: 3, 6: 3, 7: 3, 8: 3, 9: 3, 10: 3, 11: 3, 12: 3, 13: 3, 14: 3, 15: 3, 16: 3, 17: 3, 18: 3, 19: 3, 20: 3, 21: 3, 22: 3, 23: 3, 24: 3, 25: 3, 26: 3, 27: 3, 29: 2, 30: 2, 31: 1, 32: 1, 33: 1, 42: 1, 47: 2}
```

## Direct SAT and saved handoff

For the exact physical prefix, each CaDiCaL run used all positives, operator and shared-guard bounds, at least 19 guard reads and a 90-second limit. The first run seeded negative rows 1,2,39,317,434; the second used the two default negative inputs only (the explicit seed 0 is already included). Both returned UNKNOWN. A third 90-second run with the same options as the second logged its first model. Replaying the saved 63-gate circuit on all 520 inputs passed all 52 positives and only 7 of 468 negatives; it gives 461 false positives. The first two failures have global row indices 53 and 54. This is a rejected candidate.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(6,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(6,45) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 1 decoded candidates
case35-h19-6-19-mask2-grouped-86.jsonl.gz [(20, 8), (21, 3)]
case35-h19-6-19-mask2-weighted-86.jsonl.gz []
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
ranks / sha256 9929 41f4415019609edde29605a9070da0a62cbcf1065c4f4b1c1bd7d91d794d6126
covered / residual / maximal 1511 1074 892
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 220 259
mask / distinct / distinct missing / layouts missing 3 531 27 46
double-masked maximal representatives 23
next / down-set (8, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342344 178 204 62 250 122 ac4a90dda24f745735765e7e1d8a1b0927bc278a957918d2858e8ee4a5026383
survivors with marginal but no common-pool coverage 0
```

## Reproduction

From the research checkout, with CADICAL set to the executable from the pinned toolchain:

```sh
s=research/results/case35-h19-6-19-mask2
python research/order3_case35_mask_three_profile_minimum.py --wire 6 --critical "$s-critical-86.json" --core-bound "$s-core-bound-86.json"
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-85.json.gz" 4977a51143d06df5453762caba28a76afb5fc92eab0dd2141dac60fc546cdd96 "$s-grouped-86.jsonl.gz" "$s-weighted-86.jsonl.gz" --case 6 19 2
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 6 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 6 45 --all-positives --negative-seed 0 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
# research checkout root
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-6-19-mask2-postmask-frontier-85.json.gz
h=4977a51143d06df5453762caba28a76afb5fc92eab0dd2141dac60fc546cdd96
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-6-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-86.jsonl.gz" --pair 6 19 --mask 2 >/tmp/disc86
python -u "$p" verify "$f" "$h" "$s-grouped-86.jsonl.gz" --pair 6 19 --mask 2 --output /tmp/left86.gz >/tmp/ver86
h=$(gzip -dc /tmp/left86.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left86.gz "$h" "$s-weighted-86.jsonl.gz" --pair 6 19 --mask 2 >/tmp/wgt86
python -u "$p" verify /tmp/left86.gz "$h" "$s-weighted-86.jsonl.gz" --pair 6 19 --mask 2 --output /tmp/last86.gz >/tmp/end86
if grep -q 'union, maximal 0 0 0 0' /tmp/end86; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-85.json.gz" c5f799956abbadbff91fed7db279e243b264ffe83b1d51fe7c7cfc46ade0e1e2 86 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --ledger "$s-grouped-86.jsonl.gz" --ledger "$s-weighted-86.jsonl.gz" >/tmp/all86
fi
```

Copy the theorem and statement to the checker checkout and run:

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskSixProfileMinimum.lean research/statements/PlaneCase35MaskSixProfileMinimum.txt check
```
