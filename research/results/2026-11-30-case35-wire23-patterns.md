# L-meta-2625 · checkpoint 99 · wire 23 and three-branch test patterns

Parent research commit 58b13cc4e053181a2ef39756a6917860997bdc50. November 30 public status: conjectural. The desk listed the unit as not_open / set_aside. No lease acquired or released. Reviewed 136 heads on the fork and the account's four upstream PRs. PRs 7762 and 8170 are merged with acceptance comments and no outstanding changes. The two narrower lemmas are preserved on the fork. The project only accepts outside PRs for desk statements or eligible leased reductions.

## Restricted circuit search

Case 35 with exactly 19 guard-reading AND gates, ten ordinary AND gates and at most 19 suffix OR gates. The third OR combines raw wire 23 with wire 19 AND guard 32. The starting frontier has 119 distinct sixth ordinary AND products on 52 positive and 468 negative tests, with 70 maximal representatives. Grouped discovery used four workers, started with groups of four, and bisected unsuccessful groups. It produced 26 certified pools. Python integer replay found 19 certificates with OR floor 20 and seven with floor 21. Together they exclude all 119 products under the stated budget. An exact set-cover search found that 24 of these 26 suffice and are necessary within this ledger. The weighted stage received zero candidates. Separately, physical 63-gate synthesis for this fixed prefix, with at least 19 guard reads, operator bounds and the shared guard, used all positives and five seeded negatives. The 180-second CaDiCaL run returned UNKNOWN on 59 encoded rows with zero decoded candidates.

## Three-branch implication and exact test patterns

A row suite passes a branch if it distinguishes each candidate product from each raw and guarded donor on a mismatch row. Wires 21, 22 and 23 give 30,452 physical comparisons. Lean checks the 73, 64 and 64 inclusion-minimal masks, respectively. Every suite passing any two distinct branches must contain the same fixed set of 49 positive rows: indices 0 through 51 except 24, 25 and 27. Conversely, containing that set suffices to pass all three. Thus exactly two passes are impossible. Empty rows witness zero passes; three explicit 48-row suites each pass exactly one branch; the fixed set passes all three. The fixed rows form the unique smallest common suite for each of the three pairs. For each wire there are four fixed rows not forced by a singleton in its own masks, with the three four-row exceptions pairwise disjoint. The replay matches the Lean literals to the physical frontiers. Among all 20 guarded-wire branches reviewed (340,676 comparisons), exactly these three pass on this fixed suite.

Wire 23 alone has 10,948 comparisons, 6,985 distinct mismatches and 64 inclusion-minimal masks. The second Lean theorem gives a 48-row example and a lower bound of 48: 45 singleton rows are forced and the residual obligations need at least three additional rows. HiGHS returned matching primal and dual bounds of 48 within its 60-second limit. Two independent counting methods yield 1,898 optimal suites with 46 positives and two negatives and nine with 47 positives and one negative.

## Checks and resumption

Both one-file branches use upstream eed06b1a83560d2f75905beebe925aa7f067ac87. The pinned Lean 4.36.0 project checker accepted the finite test-suite theorems. Their theorem and definition source hashes were checked against the manifests. The physical frontier exclusion is a separate replayed computation, and the unrestricted 63-gate lower bound is still open.

- Three-wire theorem 392cef020bf5c79124e65d67070061ea361cbf08.
- Wire-23 row minimum d3959203ab868e1489cbbce1767e9b2f003b62e6.

```text
2026-11-30T11:24:36.784Z [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]
ACCEPTED (check): PEqualNP.Research.PlaneCase35ThreeWireTestPatterns; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1722 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskTwentyThreeProfileMinimum; axioms [Quot.sound, propext, Classical.choice]; kernel re-checked 1730 constants
ranks / sha256 10443 7394ec3f0bc18cb11c3a144108cf69d0606db0e933fe8d050bca0d8a2b4e5cf1
covered / residual / maximal 1553 1032 878
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 226 246
mask / distinct / distinct missing / layouts missing 2 669 183 222
mask / distinct / distinct missing / layouts missing 3 531 24 40
double-masked maximal representatives 22
next / down-set (19, 24, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2706 340855 17 79 13 81 52 98bb346cca730f2f168168d799e7484c7866a55214821ede2b960fb8ae91897a
survivors with marginal but no common-pool coverage 0
```

## Replay

Use a fresh research checkout, with CADICAL set to the pinned binary.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 23 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-23-mask1-postmask-frontier-98.json.gz
h=778f007f3c6174262be4c7bd4859204f77f040c5345f82030c21f9b4b3e98ca0
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-23-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-99.jsonl.gz" --pair 19 23 --mask 1 >/tmp/disc99
python -u "$p" verify "$f" "$h" "$s-grouped-99.jsonl.gz" --pair 19 23 --mask 1 --output /tmp/left99.gz >/tmp/ver99
h=$(gzip -dc /tmp/left99.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left99.gz "$h" "$s-weighted-99.jsonl.gz" --pair 19 23 --mask 1 >/tmp/wgt99
python -u "$p" verify /tmp/left99.gz "$h" "$s-weighted-99.jsonl.gz" --pair 19 23 --mask 1 --output /tmp/last99.gz >/tmp/end99
if grep -q 'union, maximal 0 0 0 0' /tmp/end99; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-98.json.gz" 8e59e531e009884a9733cf25a6e197e3da25220a1b5b44d93a793633382cf971 99 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --skip-empty --ledger "$s-grouped-99.jsonl.gz" --ledger "$s-weighted-99.jsonl.gz" >/tmp/all99
fi
python research/order3_case35_three_wire_test_patterns.py
python research/order3_case35_mask_three_profile_minimum.py --wire 23
python research/order3_case35_masked_certificate_cover.py "$f" 778f007f3c6174262be4c7bd4859204f77f040c5345f82030c21f9b4b3e98ca0 "$s-grouped-99.jsonl.gz" --case 19 23 1
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35ThreeWireTestPatterns.lean research/statements/PlaneCase35ThreeWireTestPatterns.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskTwentyThreeProfileMinimum.lean research/statements/PlaneCase35MaskTwentyThreeProfileMinimum.txt check
```

```text
group size, passed: [((2, True), 1), ((4, False), 8), ((4, True), 9)]
group size, passed: [((2, True), 16)]
floor histogram [(20, 19), (21, 7)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 119 26 24
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(23,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
targets / wires / comparisons / distinct / minimal 119 46 10948 6985 64
minimum and selected row indices 48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 44, 45, 46, 47, 48, 49, 50, 51, 71]
forced positives / minimum for pure positive and pure negative clauses 45 46 0
positives / negatives / extendible positive sets / suites 46 2 1 1898
positives / negatives / extendible positive sets / suites 47 1 1 9
positives / negatives / extendible positive sets / suites 48 0 0 0
wire / rows without a singleton requirement 21 [32, 33, 34, 35]
wire / rows without a singleton requirement 22 [36, 37, 38, 39]
wire / rows without a singleton requirement 23 [40, 41, 42, 43]
branches / physical comparisons / branches passed by fixed suite 20 340676 (21, 22, 23)
```
