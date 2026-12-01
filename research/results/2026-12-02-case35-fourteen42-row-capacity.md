# Checkpoint 133 · L-meta-2625 · third OR(14,42)

Continued from ef2daff6c4abee04299d810180a13f411343e51f. Project export 2026-12-01T21:20:01.718Z lists L-meta-2625 as a conjecture. Reviewed 178 fork branches. No open PR by seankim96. Upstream #7762 and #8170 were merged and accepted, with no actionable requests. No lease acquired or changed for this auxiliary statement. Fork one-file commit 8b1b8618bda273e8c2d6a0e5e8a1676f896e1a4d. No desk unit or authorized cut requests this standalone statement.

## Case and method

Case 35 with third OR(14,42), mask 0. Exactly 19 AND gates read guard 32, ten ordinary ANDs occur, at most 19 suffix ORs. The sixth ordinary AND frontier contains 350 independent products and 64 dependent products, all 64 in the independent set. Thus 350 distinct candidates and 141 maximal elements. The inherited reduction uses 52 positive and 468 negative rows. The search processes maximal elements but replays coverage for the full input. The 84 grouped records left 18 products with one maximal representative. One weighted certificate removed all 18. Among the 350 products, 217 have a best recorded suffix OR floor of 20 and 133 have a floor of 21, both above 19. This closes the restricted case. The unrestricted question remains open.

Grouped search: four workers, groups up to four, bisection on failure, 900s wall limit including weighted fallback. Each weighted objective has a 12s optimization limit. A successful search record is accepted only after exact integer replay. Separately CaDiCaL ran on the concrete prefix listed below with at least 19 guard reads and a 180s limit. UNKNOWN means no decision.

## Exact capacity under an exception budget

Let each row have nonnegative cap c, with common budget b. At most r rows may exceed b. Partition the caps into hi (r rows) and lo at a threshold b+t, so all hi caps are at least that threshold and all lo caps at most that threshold. Lean proves the exact attainable maximum is sum(hi) + sum(min(c,b) for c in lo). Equivalently, there exists a capped allocation with total at least need and at most r exceptions if and only if this maximum reaches need. The upper bound charges t for each exception plus the excess of each cap over b+t. Filling hi to capacity and lo to its clipped budget attains equality. Ties and empty parts are included. If fewer than r caps exceed b, filling all caps is already feasible.

On each replayed certificate use packing width plus charged trace as total demand, and the original row packing widths plus 16 as individual caps. Increasing r until the capacity first reaches the demand computes a sharp minimum exception count in this independent-cap model. For each product and each budget separately, the output gives the strongest recorded lower bound over eligible donor pairs. Circuit-to-certificate replay and per-product histograms are computed in Python. The general capacity equivalence is the statement checked by Lean. Its maximizing allocation is an integer vector.

The initial external statement grouped the implication and equivalence differently, giving REJECTED (statement). The corrected statement uses the same quantified hypotheses as the theorem. Pinned Lean 4.36.0. Repository checker at 28164b458838a782a295f813b2160036f737cbe7; relevant checker inputs compared with upstream 91b06d091dbfdb4b64d1eff032d60f6399abccc6. ACCEPTED (check): PEqualNP.Research.PlaneCase35BudgetedRowCapacity; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2162 constants.

```text
group size, passed: [((1, True), 1), ((4, False), 31), ((4, True), 4)]
group size, passed: [((2, False), 18), ((2, True), 44)]
group size, passed: [((1, False), 1), ((1, True), 35)]
floor histogram [(20, 52), (21, 32)]
independent, dependent, union, maximal 18 0 18 1 9e5064cff776c235c762d894de43797317d25a9a7135deddbbeeb629e87198cb
0x200024180010 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
records / independent / dependent / union / covered 85 350 64 350 350
suffix OR floor [(20, 217), (21, 133)]
rows above 20 [(2, 5), (3, 14), (4, 38), (5, 31), (6, 19), (7, 25), (8, 7), (9, 29), (10, 39), (11, 20), (12, 9), (13, 19), (14, 28), (15, 2), (16, 6), (17, 6), (18, 12), (19, 38), (20, 3)]
rows above 21 [(0, 217), (1, 15), (2, 19), (3, 16), (4, 16), (5, 4), (6, 10), (7, 5), (8, 43), (9, 2), (10, 3)]
rows above 22 [(0, 350)]
4830 exact minima checked by independent enumeration (0..4 rows, caps and budgets 0..4)
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(14,42) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-14-42-mask0-grouped-133.jsonl.gz [(20, 52), (21, 32)]
case35-h19-14-42-mask0-weighted-133.jsonl.gz [(20, 1)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (14, 42, 0) 2652 332741 0 0 0
ranks / sha256 11919 5bdf9d4ec90bae93c76f6f4747fbd92fa4777270d746936bf6ec10079bcb1dd5
covered / residual / maximal 1633 952 843
mask / distinct / distinct missing / layouts missing 0 969 776 779
mask / distinct / distinct missing / layouts missing 1 897 206 226
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (14, 42, 1) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2651 332339 5 77 5 77 53 81391152a1465b6e3b8c57ad18ec7a15627ff25236ede20217e3b3481eecaf4b
survivors with marginal but no common-pool coverage 0
PlaneCase35BudgetedRowCapacity 95 verified source hashes
```

## Replay

The incremental census checked the previous archive digest, counts and successor. The full replay below recomputes the earlier cases as well.

```bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-14-42-mask0-postmask-frontier-132.json.gz
h=55b9abf12bba2c63ce4c8fe2f1c18be602885804856457e6db7f6163f4058920
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-14-42-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-133.jsonl.gz" --pair 14 42 --mask 0 >/tmp/disc133
python -u "$p" verify "$f" "$h" "$s-grouped-133.jsonl.gz" --pair 14 42 --mask 0 --output /tmp/left133.gz >/tmp/ver133
h=$(gzip -dc /tmp/left133.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left133.gz "$h" "$s-weighted-133.jsonl.gz" --pair 14 42 --mask 0 >/tmp/wgt133
python -u "$p" verify /tmp/left133.gz "$h" "$s-weighted-133.jsonl.gz" --pair 14 42 --mask 0 --output /tmp/last133.gz >/tmp/end133
OPENBLAS_NUM_THREADS=1 python research/order3_case35_fourteen42_capacity.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35BudgetedRowCapacity.lean research/statements/PlaneCase35BudgetedRowCapacity.txt check
set -eu
r=research/results
s=$r/case35-h19-14-42-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-132.json.gz" "552dbd59b5d5df5c7a53f91d74493dec05c7b46ef13d121eac6c21eaf17fa8bf" 133 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --skip-empty --ledger "$s-grouped-133.jsonl.gz" --ledger "$s-weighted-133.jsonl.gz" >/tmp/all133
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 14 42 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit133.txt --solver "$CADICAL"
```

Uncompressed artifact hashes

```text
570d5902731d3eb7d838d824b3bef2a78fa8a5d409074456f7301a1a3e2272c6  case35-h19-14-42-mask0-grouped-133.jsonl.gz
b5b58c467bab632b04baa494369d59de1981a951d06a723ec13fe7cffe3c0103  case35-h19-14-42-mask0-weighted-133.jsonl.gz
81391152a1465b6e3b8c57ad18ec7a15627ff25236ede20217e3b3481eecaf4b  case35-h19-14-42-mask1-postmask-frontier-133.json.gz
5bdf9d4ec90bae93c76f6f4747fbd92fa4777270d746936bf6ec10079bcb1dd5  case35-h19-postmask-ranks-133.json.gz
```
