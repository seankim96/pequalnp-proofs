# Checkpoint 130 · L-meta-2625 · OR(13,44), mask 0

Resumed from dee900186b28abf77813aa80fc8c24b36a7747ca. The project export at 2026-12-01T18:30:05.442Z still marks L-meta-2625 as a conjecture. Reviewed 175 fork heads and author PRs. #7762 and #8170 are merged with ACCEPTED feedback and no outstanding requests. No author PR was open. No lease acquired, renewed or released for this auxiliary case. The desk does not solicit this statement as a separate unit or reduction. One-file fork commit fbf33b13cc21e2d3a2985a50add296330921c99d.

## Constraints and budgets

Fix the inherited case-35 gate history and third OR(13,44), mask zero. Exactly 19 AND gates read guard 32, ten ordinary AND gates occur, and the suffix OR budget is 19. Parent frontier for the sixth ordinary AND: 471 independent and 211 dependent products, disjoint, 682 distinct and 265 maximal. Parent archive and frontier hashes appear in the replay commands. Grouped search with width four and four workers, integer replay, and weighted fallback shared an 1100s wall cap; weighted objectives used 12s each. Independent CaDiCaL search at the same prefix allowed at least 19 guard reads and had a 180s solver limit. A timeout is UNKNOWN. The unrestricted 63-gate lower bound is open.

## Robustness of the row-counting argument

For each replayed certificate let k count its negative witness rows and N be the sum of the packing width and the lower bound on charged trace entries. Each row can contribute at most its packing width plus 16 entries from two eight-bit traces. We use the largest original packing width, including when replay trimmed a packing. With c the nonnegative excess of this upper bound over 20, the generator chooses the largest d below k for which 20k + cd < N. Even if d rows are discarded, some retained row must demand at least 21 units. Indeed if every retained row demanded at most 20, the original total could not exceed 20k + cd. Under the inherited capacity of g+1 per row, this contradicts a suffix budget of 19 OR gates.

Lean proves this statement for arbitrary retained and erased demand lists satisfying the recorded total, counts and erased-row cap, for every distinct profile. Matching profiles to circuit products, replaying integer certificates and the trace assumptions are separate from the Lean statement. The deletion result assumes the original certified demand total. It does not establish that running synthesis on a reduced test set gives the same total. Best reported deletion budgets and strongest OR floors are taken independently over eligible certificates for each product.

Pinned Lean 4.36.0, repository checker at 28164b458838a782a295f813b2160036f737cbe7; verified checker, toolchain, manifest and definitions against upstream cca1c9394a2d4202b583d3da9f3edf24ac5485f1. ACCEPTED (check): PEqualNP.Research.PlaneCase35Thirteen44RowLoss; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2152 constants.

```text
group size, passed: [((1, True), 1), ((4, False), 37), ((4, True), 29)]
group size, passed: [((2, False), 26), ((2, True), 48)]
group size, passed: [((1, False), 1), ((1, True), 51)]
floor histogram [(20, 90), (21, 39)]
independent, dependent, union, maximal 2 0 2 1 820a058841ad7e53017644b0f4ce73cd2f76733224d80bbcc7463b4c9a1e82d5
0x890120000000822a055402a282905c448090101248052010a40922808577ff7fedffff397c000091001352dbf7ff3d7fbfe7b9efbfebebd8efb8a0a02408800f MILP statuses [(129, -8, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
frontier / covered / residual 682 682 0
OR cost floor [(20, 493), (21, 189)]
guaranteed lost rows [(0, 11), (1, 23), (2, 57), (3, 37), (4, 40), (5, 85), (6, 56), (7, 82), (8, 43), (9, 23), (10, 63), (11, 39), (12, 4), (13, 58), (14, 20), (15, 16), (16, 18), (17, 7)]
distinct aggregate profiles 125
PlaneCase35Thirteen44RowLoss 95 verified source hashes
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(13,44) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-13-44-mask0-grouped-130.jsonl.gz [(20, 90), (21, 39)]
case35-h19-13-44-mask0-weighted-130.jsonl.gz [(20, 1)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (13, 44, 0) 2719 343562 0 0 0
ranks / sha256 11767 78031b212ef3fd3660126ac4206624fdb7f0c937964ddfccc6e8bd52b99a9710
covered / residual / maximal 1627 958 846
mask / distinct / distinct missing / layouts missing 0 969 780 783
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (14, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332381 81 226 55 238 129 f1cd2b09cb8a451584237038821f7a731a62bb320d3a54db3c62f747042a3309
survivors with marginal but no common-pool coverage 0
```

## Replay

From the research branch, the following census command replays all historical cases; this run extended the authenticated archive after checking the parent aggregate and successor.

```bash
timeout 1100 bash <<'GROUPED'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-13-44-mask0-postmask-frontier-129.json.gz
h=fa657d62f0f88d1df115e0e0a4b2d5f44e8fddadb818863e2b160897fb585e5e
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-13-44-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-130.jsonl.gz" --pair 13 44 --mask 0 >/tmp/disc130
python -u "$p" verify "$f" "$h" "$s-grouped-130.jsonl.gz" --pair 13 44 --mask 0 --output /tmp/left130.gz >/tmp/ver130
h=$(gzip -dc /tmp/left130.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left130.gz "$h" "$s-weighted-130.jsonl.gz" --pair 13 44 --mask 0 >/tmp/wgt130
python -u "$p" verify /tmp/left130.gz "$h" "$s-weighted-130.jsonl.gz" --pair 13 44 --mask 0 --output /tmp/last130.gz >/tmp/end130
GROUPED
OPENBLAS_NUM_THREADS=1 python research/order3_case35_thirteen44_row_loss.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Thirteen44RowLoss.lean research/statements/PlaneCase35Thirteen44RowLoss.txt check
set -eu
r=research/results
s=$r/case35-h19-13-44-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-129.json.gz" "23bdbf04e42a890e0cb0da1281d84413be21301575568a82da307082acf232a7" 130 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --skip-empty --ledger "$s-grouped-130.jsonl.gz" --ledger "$s-weighted-130.jsonl.gz" >/tmp/all130
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 13 44 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit130.txt --solver "$CADICAL"
```

Uncompressed SHA-256

```text
ccee0e5ec70d40b49c298b2d518e75b751394d95076e92618bef1ec61545a514  case35-h19-13-44-mask0-grouped-130.jsonl.gz
768056aaa6647e74a8f963967321c50972cfc30be21f8e80b2aceb5a7c6f5143  case35-h19-13-44-mask0-weighted-130.jsonl.gz
f1cd2b09cb8a451584237038821f7a731a62bb320d3a54db3c62f747042a3309  case35-h19-14-36-mask0-postmask-frontier-130.json.gz
78031b212ef3fd3660126ac4206624fdb7f0c937964ddfccc6e8bd52b99a9710  case35-h19-postmask-ranks-130.json.gz
```
