# L-meta-2625 · checkpoint 100 · wire 24 and four-branch minimum suites

Research parent `b095c5dea2b1fdd6784b73ebe13d8763f507dadf`. Project export 2026-11-30T12:27:02.959Z lists the target as conjectural. The desk returned `not_open / set_aside` for L-meta-2625. No lease was issued, renewed or released in this session. The fork had 138 branch heads at the initial check. All four upstream PRs authored by seankim96 were merged, including #7762 and #8170, each with an accepted intake result and no actionable review. Outside intake admits desk statements and eligible reductions. The following finite lemmas have single-file comparison branches on the fork, all based on `031c4c05808ba26eec4f74d5d21c64c088c42f8d`.

## Restricted physical branch

Starting from the 99th checkpoint, case 35, guarded OR configuration (19, 24, 1), third OR output wire 24 OR (wire 19 AND wire 32). The fixed prefix is specified by the synthesis command below. The ranked frontier covers the sixth ordinary AND in this prefix under exactly 19 guard-reading ANDs, ten ordinary ANDs and a suffix allowance of 19 ORs. The input has 52 positive and 468 negative rows. Of 79 independent and 13 dependent products, 81 are distinct, and 52 are maximal. Grouped discovery with four workers and initial groups of four found 21 preload pools. Replaying the integer certificates gave ten OR floors of 20 and eleven of 21. Every one of the 81 targets is covered, so this branch under the stated gate budgets is excluded. The weighted pass started empty. There is no unrestricted circuit lower-bound conclusion.

In the recorded list of 21 pools, precisely 19 are necessary and sufficient to cover both the fixed anchor and every target (the assigned pool may depend on the target). The upper witness drops zero-based indices 17 and 19. A packing of 19 targets with disjoint eligible-pool sets proves the lower bound. The Lean theorem checks this cover on the literal target and pool arrays. The physical replay separately authenticates those arrays and the OR floors. Sixty-eight targets have one eligible pool, thirteen have two. Indices 17 and 19 are the only individually dispensable pools, so the size-19 cover is unique in this list.

## Branch-specific and shared tests

Each target/donor comparison specifies the rows on which a raw or guard-masked donor violates a required positive or a forbidden negative. A passing suite intersects every such mismatch mask. Wire 24 gives 7,452 target/donor comparisons, 4,656 distinct mismatch masks and 51 inclusion-minimal masks. A 60-second HiGHS limit gave optimal status with matching bounds of 36. The Lean proof verifies a 36-row witness and a universal lower bound for the literal masks. Of those 36 rows, 32 specific positive rows are mandatory. The Python replay gives 8,694 optimal suites with 34 positives and two negatives, and 120 with 35 positives and one negative, using two independent counts.

For wires 21, 22, 23 and 24 together, we reconstructed 37,904 physical comparisons and reduced their union to 51 inclusion-minimal masks. All 49 positives in the old common suite (indices 0–51 except 24, 25 and 27) remain mandatory. After these rows, two masks remain, with 69 and 81 elements. Their intersection has 54 rows, all negative. In the union, one remaining mask is purely negative. The joint Lean theorem proves every cover needs at least 50 rows and classifies every optimum: insert exactly one of those 54 named negative rows into the fixed positives. Each such insertion works. This is an exact finite test-suite theorem.

Separately the direct CaDiCaL synthesis used a 180-second wall budget, seeded with all positives and negatives 8, 102, 243, 404 and 421. It reported UNKNOWN on 59 encoded rows and decoded no candidates. The solver did not certify infeasibility.

## Verification and resumption

Lean leanprover/lean4:v4.36.0, Mathlib pinned by the upstream manifest. Ran the checker from the same upstream revision as the prepared branches, rechecked the reported source manifests and matched the theorem literals to the physical replay. Preliminary concurrent verifier runs terminated with signal 9; the listed verdicts are from the completed sequential runs. The next frontier is (19, 25, 1), with 223 distinct candidates (86 maximal).

- PlaneCase35MaskTwentyFourProfileMinimum — b746f0d221fdfb1d45eeeedf3bade33b27771e8b
- PlaneCase35WireTwentyFourMinimumPools — 3c1849db2ae917e1ed4a688593934cfd8c1c1aca
- PlaneCase35FourWireMinimumTests — 7a236d65d18cf785dc7cf3c030134e40f2e19e30

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskTwentyFourProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2162 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35WireTwentyFourMinimumPools; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2150 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35FourWireMinimumTests; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2155 constants
fresh (19, 24, 1) 2706 340855 0 0 0
ranks / sha256 10464 b911cabe9f86409ba806fefa968be8fbfd2e478e62de313059ed3a59d4b98a76
covered / residual / maximal 1556 1029 877
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 225 245
mask / distinct / distinct missing / layouts missing 2 669 181 220
mask / distinct / distinct missing / layouts missing 3 531 24 40
double-masked maximal representatives 22
next / down-set (19, 25, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2712 342115 14 223 14 223 86 a957f5d7994228b0370f5b867bb17b223ffaa38e53ae6eba15f0dca99288ddd7
survivors with marginal but no common-pool coverage 0
```

## Reproduction

From a research checkout, set CADICAL to the CaDiCaL binary shipped in the pinned Lean distribution.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 24 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-24-mask1-postmask-frontier-99.json.gz
h=98bb346cca730f2f168168d799e7484c7866a55214821ede2b960fb8ae91897a
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-24-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-100.jsonl.gz" --pair 19 24 --mask 1 >/tmp/disc100
python -u "$p" verify "$f" "$h" "$s-grouped-100.jsonl.gz" --pair 19 24 --mask 1 --output /tmp/left100.gz >/tmp/ver100
h=$(gzip -dc /tmp/left100.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left100.gz "$h" "$s-weighted-100.jsonl.gz" --pair 19 24 --mask 1 >/tmp/wgt100
python -u "$p" verify /tmp/left100.gz "$h" "$s-weighted-100.jsonl.gz" --pair 19 24 --mask 1 --output /tmp/last100.gz >/tmp/end100
if grep -q 'union, maximal 0 0 0 0' /tmp/end100; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-99.json.gz" 7394ec3f0bc18cb11c3a144108cf69d0606db0e933fe8d050bca0d8a2b4e5cf1 100 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --skip-empty --ledger "$s-grouped-100.jsonl.gz" --ledger "$s-weighted-100.jsonl.gz" >/tmp/all100
fi
python research/order3_case35_mask_three_profile_minimum.py --wire 24
python research/order3_case35_wire18_pool_literals.py --wire 24
python research/order3_case35_four_wire_minimum_tests.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskTwentyFourProfileMinimum.lean research/statements/PlaneCase35MaskTwentyFourProfileMinimum.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35WireTwentyFourMinimumPools.lean research/statements/PlaneCase35WireTwentyFourMinimumPools.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35FourWireMinimumTests.lean research/statements/PlaneCase35FourWireMinimumTests.txt check

```

```text
group size, passed: [((4, False), 6), ((4, True), 7)]
group size, passed: [((2, False), 2), ((2, True), 10)]
group size, passed: [((1, True), 4)]
floor histogram [(20, 10), (21, 11)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(24,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
targets / wires / comparisons / distinct / minimal 81 46 7452 4656 51
minimum and selected row indices 36 [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 15, 18, 20, 21, 22, 23, 24, 27, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 48, 49, 50, 51, 101]
forced positives / minimum for pure positive and pure negative clauses 32 34 1
positives / negatives / extendible positive sets / suites 34 2 2 8694
positives / negatives / extendible positive sets / suites 35 1 8 120
81 21 19 19 [2, 5, 14, 16, 19, 21, 22, 24, 25, 28, 30, 33, 34, 37, 50, 58, 59, 62, 63]
chosen / spare [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20] [17, 19]
successful single deletions [17, 19]
pool multiplicities Counter({1: 68, 2: 13})
zero-based individually dispensable pool indices [17, 19]
products / necessary pools / minimum replayed OR floor 81 19 20
products served by just one pool 68
physical comparisons / minimal masks / mandatory rows / residual masks / optimal extensions 37904 51 49 2 54
```

Uncompressed SHA-256 values for the checkpoint files:

- `case35-h19-19-24-mask1-grouped-100.jsonl.gz` — `6b2aa40bacc6f7b12c1b4682c04e7ba6fa3a73b416126f75941c3144a9caf963`
- `case35-h19-19-24-mask1-weighted-100.jsonl.gz` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `case35-h19-19-25-mask1-postmask-frontier-100.json.gz` — `a957f5d7994228b0370f5b867bb17b223ffaa38e53ae6eba15f0dca99288ddd7`
- `case35-h19-postmask-ranks-100.json.gz` — `b911cabe9f86409ba806fefa968be8fbfd2e478e62de313059ed3a59d4b98a76`
