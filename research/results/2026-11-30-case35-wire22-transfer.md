# L-meta-2625 · checkpoint 98 · wire 22 and the exact transfer from wire 21

Parent f44c90cf69c39799c10faeed67be011f8efc02c3. On November 30 the public export still listed the unit as conjectural. The desk returned not_open / set_aside. No lease was taken, renewed or released. Reviewed 134 fork branches and the account's four upstream PRs. PRs 7762 and 8170 are merged and have no actionable changes. The two research lemmas below are narrower than the desk statement. They are preserved as separate one-file branches because the project limits outside PRs to desk statements or eligible leased reductions.

## Restricted circuit exclusion

Case 35 with exactly 19 guard-reading AND gates, ten ordinary AND gates and at most 19 suffix OR gates. The fixed third OR combines raw wire 22 with wire 19 AND guard 32. The authenticated frontier from checkpoint 97 has 101 independent and three dependent sixth ordinary AND products, with 101 distinct products and 63 maximal representatives on the 52 positive and 468 negative rows.

Starting with groups of four and splitting unsuccessful groups, the four-worker search produced 27 certified preload pools. Thirteen replay with an integer OR floor of 20, fourteen with a floor of 21. No candidate remains within the 19-OR budget. The weighted phase received zero candidates. The physical frontier and ranks were replayed in Python. The separate 180-second fixed-prefix CaDiCaL synthesis run used all positives, five seeded negatives, shared guard and operator constraints with at least 19 guard reads. Its actual verdict and encoded-row count are logged below. The unrestricted 63-gate lower bound remains conjectural.

## Joint test suites for the two adjacent wires

A suite is a subset of the 520 available rows. It passes a branch when it meets every mismatch mask between a frontier product and a raw or guarded donor. Reconstructing these comparisons for wires 21 and 22 yields 19,504 comparisons. The Lean transfer theorem characterizes every suite passing both branches: it must contain all positive rows except indices 24, 25 and 27 (indices start at zero). Those 49 required rows alone suffice. Hence the unique joint minimum has 49 rows, all positive. Passing wire 21 already forces all but four of the required rows. The suite passes wire 22 as well exactly when it contains rows 32–35. In the reverse direction the four required additional membership checks are rows 36–39. A suite may already contain some of these rows. The concrete membership equivalences and uniqueness at size 49 were checked by the kernel. The replay script verifies that the masks in the theorem are the ones derived from the two authenticated frontiers.

Wire 22 by itself has 9,292 comparisons, 5,923 distinct masks, and 64 inclusion-minimal masks. The other Lean theorem checks a 48-row example and proves every cover uses at least 48 rows. Forty-five are forced. A separate HiGHS run with a 60-second limit had matching primal and dual bounds of 48. Two independent counts on the replayed masks yielded 2,593 optimal suites with 46 positive rows and two negative rows, and 38 with 47 positive rows and one negative row. The exact row minimum concerns the comparison tests, not circuit size.

## Checked artifacts

Both one-file branches use upstream commit 7ad7cba5990367ef979b64a5ac8450f639f2a6c4. Pinned Lean 4.36.0, project checker in check mode. Both manifests' definition and theorem source hashes were compared to the local sources.

- Transfer proof commit 69183622d77a613fd127d0dc2f8db822f240b495.
- Row minimum proof commit 977c1aef22c053acd802408c20fdec31a1d40359.

```text
2026-11-30T10:21:02.621Z [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]
ACCEPTED (check): PEqualNP.Research.PlaneCase35WireTwentyOneTwentyTwoTransfer; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1723 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskTwentyTwoProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
ranks / sha256 10417 8e59e531e009884a9733cf25a6e197e3da25220a1b5b44d93a793633382cf971
covered / residual / maximal 1550 1035 879
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 227 247
mask / distinct / distinct missing / layouts missing 2 669 185 224
mask / distinct / distinct missing / layouts missing 3 531 24 40
double-masked maximal representatives 22
next / down-set (19, 23, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2712 342115 6 119 6 119 70 778f007f3c6174262be4c7bd4859204f77f040c5345f82030c21f9b4b3e98ca0
survivors with marginal but no common-pool coverage 0
```

## Replay

Use a fresh research checkout. Set CADICAL to cadical in the pinned toolchain.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 22 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-22-mask1-postmask-frontier-97.json.gz
h=3ed7d92b29efed6bff727d26851a0bd20d8997ce16455d6a1f57a97f486096e4
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-22-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-98.jsonl.gz" --pair 19 22 --mask 1 >/tmp/disc98
python -u "$p" verify "$f" "$h" "$s-grouped-98.jsonl.gz" --pair 19 22 --mask 1 --output /tmp/left98.gz >/tmp/ver98
h=$(gzip -dc /tmp/left98.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left98.gz "$h" "$s-weighted-98.jsonl.gz" --pair 19 22 --mask 1 >/tmp/wgt98
python -u "$p" verify /tmp/left98.gz "$h" "$s-weighted-98.jsonl.gz" --pair 19 22 --mask 1 --output /tmp/last98.gz >/tmp/end98
if grep -q 'union, maximal 0 0 0 0' /tmp/end98; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-97.json.gz" 4afe65a3cc2c319bef7d6e789dcd65f387730690ae549ca5724069189d0adbef 98 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --skip-empty --ledger "$s-grouped-98.jsonl.gz" --ledger "$s-weighted-98.jsonl.gz" >/tmp/all98
fi
python research/order3_case35_wire21_wire22_transfer.py
python research/order3_case35_mask_three_profile_minimum.py --wire 22
python research/order3_case35_masked_certificate_cover.py "$f" 3ed7d92b29efed6bff727d26851a0bd20d8997ce16455d6a1f57a97f486096e4 "$s-grouped-98.jsonl.gz" --case 19 22 1
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35WireTwentyOneTwentyTwoTransfer.lean research/statements/PlaneCase35WireTwentyOneTwentyTwoTransfer.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskTwentyTwoProfileMinimum.lean research/statements/PlaneCase35MaskTwentyTwoProfileMinimum.txt check
```

```text
group size, passed: [((3, False), 1), ((4, False), 7), ((4, True), 8)]
group size, passed: [((1, True), 1), ((2, False), 3), ((2, True), 12)]
group size, passed: [((1, True), 6)]
floor histogram [(20, 13), (21, 14)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 101 27 24
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(22,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
targets / wires / comparisons / distinct / minimal 101 46 9292 5923 64
minimum and selected row indices 48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 59]
forced positives / minimum for pure positive and pure negative clauses 45 46 0
positives / negatives / extendible positive sets / suites 46 2 2 2593
positives / negatives / extendible positive sets / suites 47 1 4 38
positives / negatives / extendible positive sets / suites 48 0 0 0
source / target / additional required rows 21 22 [32, 33, 34, 35]
source / target / additional required rows 22 21 [36, 37, 38, 39]
comparisons / jointly necessary and sufficient rows 19504 49
```
