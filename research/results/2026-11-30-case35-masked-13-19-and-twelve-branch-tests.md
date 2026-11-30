# L-meta-2625 · checkpoint 91 · four new mandatory tests

Parent on research/circuit-lower-bounds: 678fed92aa7070b790bfc31f00ea4e10784b202a. Project export at 2026-11-30T03:29:25.412Z shows node 2625 conjectural. The targeted desk request returned gap null, not open. No lease acquired, renewed or released. The fork had 121 branches including both previous one-file proofs. Reviewed the four authored upstream PRs. #7762 and #8170 are merged with accepted checker comments and no requested changes. No upstream submission for these independently checked research lemmas.

## Restricted physical case

Fix case 35, third OR column wire 13 OR (wire 19 AND wire 32), 19 guard-reading ANDs, ten ordinary ANDs, and a budget of 19 remaining OR gates. Replay on the parent's authenticated frontier of 194 distinct sixth ordinary AND products, including 78 maximal representatives. Input set: 52 positive and 468 negative boundary rows. Four workers tried groups of up to four products and bisected failed groups. Integer certificate replay found 29 certificates. Twenty imply an OR floor of 20 and nine a floor of 21. Their joint coverage eliminates every candidate at budget 19. No product reached the 12-second-per-objective weighted fallback. This result depends on the specified gate and prefix restrictions.

```text
group size, passed: [((2, True), 1), ((4, False), 7), ((4, True), 12)]
group size, passed: [((2, False), 2), ((2, True), 12)]
group size, passed: [((1, True), 4)]
floor histogram [(20, 20), (21, 9)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 194 29 29
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
```

Using the pinned CaDiCaL executable on the physical prefix, the 180-second search with all positives, five seeded negatives, operator bounds, shared guard budget and at least 19 guard reads ended UNKNOWN. Zero candidates decoded. This search did not settle unrestricted 63-gate synthesis.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 13 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
```
```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(13,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
```

## Sharp test-suite change after adding wire 13

A test hits a mismatch when substituting the donor would lose a necessary positive or add a forbidden negative. Reconstructing raw and guard-masked donors across twelve frontiers gives 231,288 comparisons and 125,490 different mismatch masks. Of these, 109 suffice, since hitting a subset implies hitting each superset. The preceding eleven frontiers had exactly 105 inclusion-minimal masks. All 105 remain, and the other four are precisely the singleton rows 19, 26, 29 and 45. For any suite of any size, the twelve-frontier requirements are therefore equivalent to the eleven-frontier requirements plus those four mandatory positives. The Python replay checks the literal set difference from authenticated frontiers.

The physical comparisons that force these four tests are especially simple: all six use the new OR column itself as the unmasked donor. In the replay's sorted, zero-based product order, row 19 is forced by products 75 and 109, row 26 by product 80, row 29 by products 83 and 110, and row 45 by product 99. Each such product differs from that donor on exactly one of the 520 tested rows under the positive-loss/negative-gain mismatch criterion. Thus any test suite omitting that row misses an explicit substitution.

Kernel result for the 109 literal requirements: every suite needs 50 positives and five negatives, with an explicit 55-row suite. Forty-nine singleton positives and the disjunction on positive rows 24, 25, 27 give the positive floor. The negative bound follows via 14 all-negative masks and 21 covering profiles. The previous minimum was 51. Every one of the 52 previous optimal suites misses the four additional rows. Adjoining all four produces the 52 current optima, in bijection. The same six-row extension file is reused with the new 49-row forced set. The 52 count was independently checked by integer enumeration and CaDiCaL blocking with a 120-second budget per query. The UNSAT below concerns unlisted test suites only.

```text
branches / comparisons / distinct / minimal 12 231288 125490 109
additional singleton requirements [19, 26, 29, 45]
forced / additional / exact joint minimum 49 6 55
positives / negatives / joint suites 49 6 0
positives / negatives / joint suites 50 5 52
positives / negatives / joint suites 51 4 0
positives / negatives / joint suites 52 3 0
positives / negatives / joint suites 53 2 0
positives / negatives / joint suites 54 1 0
positives / negatives / joint suites 55 0 0
rows common to all optima / rows in their union 49 66
smallest equivalent branch families [(0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 13)]
all but last blocked SAT, expected suite recovered
all blocked UNSAT
```

For wire 13 alone the finite optimum is 48. A 60-second HiGHS search reached a primal and dual bound of 48. Exact enumeration found 88 minimum suites in two possible compositions.

```text
targets / wires / comparisons / distinct / minimal 194 46 17848 10228 85
minimum and selected row indices 48 [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 74]
forced positives / minimum for pure positive and pure negative clauses 44 46 0
positives / negatives / extendible positive sets / suites 46 2 1 73
positives / negatives / extendible positive sets / suites 47 1 1 15
positives / negatives / extendible positive sets / suites 48 0 0 0
```

## Lean and reproducibility

Official pinned Lean 4.36.0 checker, check mode. Both one-file theorems passed the plain-source and import screens. Each checker manifest was replayed against source bytes for all 87 definition modules and the respective theorem. The checker, verifier, toolchain, and definition sources match upstream 12ae6f5e72a0de7c2fa54fda83d0e6299b241285.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskThirteenProfileMinimum; axioms [Quot.sound, propext, Classical.choice]; kernel re-checked 1730 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35TwelveBranchTestBalance; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1736 constants
```

Fork commits: [single frontier](https://github.com/seankim96/pequalnp-proofs/commit/4e7b859c00dee7f4eebbc9f5ae3afe4ce0f07de2) and [twelve frontiers](https://github.com/seankim96/pequalnp-proofs/commit/ec1d619a0fdcd956d2537f4f9678038b5801c1e1).

From the research checkout with CADICAL set to the pinned executable:

```sh
python research/order3_case35_mask_three_profile_minimum.py --wire 13
j=research/results/case35-h19-joint
python research/order3_case35_joint_profile_minimum.py "$j-tests-91.json" --extensions "$j-optimal-extensions-90.json" --solver "$CADICAL"
set -eu
# research checkout root
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-13-19-mask2-postmask-frontier-90.json.gz
h=ac3ec96bb744700cae983a20fc2c90cb910a740562c6ac6035a8a02a1481b1d3
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-13-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-91.jsonl.gz" --pair 13 19 --mask 2 >/tmp/disc91
python -u "$p" verify "$f" "$h" "$s-grouped-91.jsonl.gz" --pair 13 19 --mask 2 --output /tmp/left91.gz >/tmp/ver91
h=$(gzip -dc /tmp/left91.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left91.gz "$h" "$s-weighted-91.jsonl.gz" --pair 13 19 --mask 2 >/tmp/wgt91
python -u "$p" verify /tmp/left91.gz "$h" "$s-weighted-91.jsonl.gz" --pair 13 19 --mask 2 --output /tmp/last91.gz >/tmp/end91
if grep -q 'union, maximal 0 0 0 0' /tmp/end91; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-90.json.gz" ac91adbe2a52d3ef03fedb05430c0f14799352f899c5a2761d1d99a0d7f8c25b 91 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --ledger "$s-grouped-91.jsonl.gz" --ledger "$s-weighted-91.jsonl.gz" >/tmp/all91
fi

```

For each theorem copy its source and expected statement into the checker checkout, then run:

```sh
for name in PlaneCase35MaskThirteenProfileMinimum PlaneCase35TwelveBranchTestBalance; do
  node tools/check-lean.mjs "lean/PEqualNP/Research/$name.lean" "research/statements/$name.txt" check || exit 1
done
```

Next frontier (deduplicated candidates and content hash):

```text
next / down-set (14, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342344 33 167 33 167 88 5556b60d0fabc6430b8e647afdc6d1c4c98e4ef3c64ef490807ab3df484a517e
survivors with marginal but no common-pool coverage 0
```
