# L-meta-2625 · checkpoint 102 · guarded wire 26

Parent b349c368b2db2c2e1cd92fb284ef22fddd1ea223. The desk marks the assignment not_open / set_aside. The public export dated 2026-11-30T14:26:06.143Z lists it as conjectural. No lease issued for this work. Checked 143 prepared fork heads, no open PRs from seankim96, and no outstanding changes on the accepted and merged PRs #7762 and #8170. No new upstream PR: the project intake requires a desk statement or an eligible reduction. The two narrower research lemmas are preserved on separate single-file branches based on 3a14f229a1d9ebe8ff2db84c9f27dc4582389d9b.

## Exclusion under fixed gate budgets

Case 35, third OR (19,26,1), computing wire 26 OR (wire 19 AND guard wire 32). Exactly 19 guard-reading AND gates, ten ordinary AND gates and at most 19 suffix ORs. The input frontier had 72 independent products, 11 dependent products, 83 distinct and 57 maximal. The grouped and weighted stages replay integer OR-floor certificates on the 52 positive and 468 negative rows. All 83 products were excluded. Six certificate pools give a suffix OR floor of 20 and nine a floor of 21. An exact cover calculation needs only 13 of the 15 pools to exclude the entire frontier. The frontier replay and direct synthesis logs below have independent verdicts. The unrestricted 63-gate question remains open. Resume from (19,27,1), with 133 distinct products and 74 maximal representatives. The cumulative third-column census now covers 1,565 of 2,585 distinct columns.

## Finite row suites

Wire 26 alone yields 7,636 target/donor comparisons, 4,958 distinct mismatch masks and 59 inclusion-minimal masks. The Lean theorem proves the exact minimum test-suite size of 33 for these literal masks. The 60-second HiGHS run attained primal and dual bounds of 33. The independent row counters find 1,276 optimal suites, each with 31 positives and two negatives. There are 29 mandatory positive rows.

Across guarded wires 21–26, 66,056 comparisons give 53 inclusion-minimal masks. The same 49 positive singleton tests are forced (all positives except 24, 25, 27). The four remaining obligations A, B, C and D have 22, 69, 81 and 177 rows. A is disjoint from both B and C. Thus a single extra row never suffices. At size 51, choose one row from A and another from the intersection of B and C, with at least one of the pair in D. The Lean theorem proves this characterization, the universal lower bound and an explicit attaining suite. A has 22 rows, the B–C intersection has 54. Of these, respectively 4 and 22 belong to D. Thus there are 4 × 54 + 18 × 22 = 612 optimal suites. An independent Python replay compares the classification to every unordered pair outside the fixed positives and checks every accepted pair consists of negative rows. This gives the first increase beyond the 50 tests for wires 21–25.

## Verification

Pinned Lean 4.36.0. The toolchain, checker source, verifier, manifest and definitions in the cached checker checkout agree with the prepared upstream base. Manifest hashes were checked against source files. Each formal verdict below concerns its finite row-suite statement. For direct circuit synthesis, the CaDiCaL wall limit was 180 seconds; a timeout has verdict UNKNOWN.

- Single-wire theorem 079e1650a0e43eb2d433aa1cacbd11cd45ae96dd.
- Six-wire theorem fe29d3b576e548959e346de08090fd106c1e36b5.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskTwentySixProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2162 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35SixWireMinimumTests; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2163 constants
group size, passed: [((1, True), 1), ((4, True), 14)]
floor histogram [(20, 6), (21, 9)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 83 15 13
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(26,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
targets / wires / comparisons / distinct / minimal 83 46 7636 4958 59
minimum and selected row indices 33 [2, 3, 5, 6, 7, 9, 10, 11, 16, 18, 21, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 46, 47, 50, 51, 55, 225]
forced positives / minimum for pure positive and pure negative clauses 29 31 1
positives / negatives / extendible positive sets / suites 31 2 2 1276
positives / negatives / extendible positive sets / suites 32 1 0 0
physical comparisons / minimal masks / mandatory rows / residual masks / minimum / suites 66056 53 49 4 51 612
ranks / sha256 10522 1f9a391660cb1a66291e44f0865a008228542a6c8c9b30bcd3fc5b1d5fd40c32
covered / residual / maximal 1565 1020 874
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 222 242
mask / distinct / distinct missing / layouts missing 2 669 175 214
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (19, 27, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2702 340044 210 88 45 133 74 6ffa5c387fb13c5cc196c570c486e40a8492e429d26bfd6659506d2ba6426e58
survivors with marginal but no common-pool coverage 0
```

## Reproduction

Set CADICAL to the binary bundled with the pinned Lean release. The grouped search uses four workers and bisects groups of four on failure. The weighted stage receives the grouped survivors.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 26 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-26-mask1-postmask-frontier-101.json.gz
h=68a3716b627b0eae7713b966d5d741549ce4e9336e3fd920039f29bca17475e1
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-26-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-102.jsonl.gz" --pair 19 26 --mask 1 >/tmp/disc102
python -u "$p" verify "$f" "$h" "$s-grouped-102.jsonl.gz" --pair 19 26 --mask 1 --output /tmp/left102.gz >/tmp/ver102
h=$(gzip -dc /tmp/left102.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left102.gz "$h" "$s-weighted-102.jsonl.gz" --pair 19 26 --mask 1 >/tmp/wgt102
python -u "$p" verify /tmp/left102.gz "$h" "$s-weighted-102.jsonl.gz" --pair 19 26 --mask 1 --output /tmp/last102.gz >/tmp/end102
if grep -q 'union, maximal 0 0 0 0' /tmp/end102; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-101.json.gz" 08f3a81a41aaa594c12d008c1a388aea294057030d0d82ef42f400ea9caafd79 102 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --skip-empty --ledger "$s-grouped-102.jsonl.gz" --ledger "$s-weighted-102.jsonl.gz" >/tmp/all102
fi
python research/order3_case35_mask_three_profile_minimum.py --wire 26
python research/order3_case35_four_wire_minimum_tests.py --last 26
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskTwentySixProfileMinimum.lean research/statements/PlaneCase35MaskTwentySixProfileMinimum.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35SixWireMinimumTests.lean research/statements/PlaneCase35SixWireMinimumTests.txt check

```

Uncompressed SHA-256 values

- case35-h19-19-26-mask1-grouped-102.jsonl.gz — 3684b81e19f46b2938b1262d29e2072e681f51464ab03e84d4902bab889cf9f3
- case35-h19-19-26-mask1-weighted-102.jsonl.gz — e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
- case35-h19-19-27-mask1-postmask-frontier-102.json.gz — 6ffa5c387fb13c5cc196c570c486e40a8492e429d26bfd6659506d2ba6426e58
- case35-h19-postmask-ranks-102.json.gz — 1f9a391660cb1a66291e44f0865a008228542a6c8c9b30bcd3fc5b1d5fd40c32
