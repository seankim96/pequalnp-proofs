# Checkpoint 131 · L-meta-2625 · OR(14,36), mask 0

Resumed from 7f527583db7e1dd479434fa942a57b40a11d43af. The project export at 2026-12-01T19:20:57.381Z still marks L-meta-2625 as a conjecture. Reviewed 176 fork heads and author PRs. #7762 and #8170 are merged with ACCEPTED feedback and no outstanding requests. No author PR was open. No lease acquired, renewed or released for this auxiliary case. The desk does not solicit this statement as a separate unit or reduction. One-file fork commit e6da220f3f87fcfe47d329d1ebf31e81e2d73ef9.

## Constraints and budgets

Fix the inherited case-35 gate history and third OR(14,36), mask zero. Exactly 19 AND gates read guard 32, ten ordinary AND gates occur, and the suffix OR budget is 19. Parent frontier for the sixth ordinary AND: 226 independent and 55 dependent products, 43 shared, 238 distinct and 129 maximal. Parent archive and frontier hashes appear in the replay commands. Grouped search with width four and four workers, integer replay, and weighted fallback shared a 900s wall cap; weighted objectives used 12s each. Independent CaDiCaL search at the same prefix allowed at least 19 guard reads and had a 180s solver limit. A timeout is UNKNOWN. The unrestricted 63-gate lower bound is open.

## Sharp overload count in the certificate row-cap model

For each certificate k negative witness rows have total demand at least N, comprising replayed packing width plus the charged trace lower bound. Each row's individual cap is its original packing width plus 16 for the two eight-bit traces. These are conservative individual upper bounds, including when integer replay trimmed a packing. Define a row to be overloaded when its demand exceeds 20. A 19-OR suffix can supply at most 20 units per row under the inherited reduction.

The Lean statement proves a lower bound r on the number of overloaded rows for **every** allocation within these caps of total at least N. It also exhibits an allocation of **exactly** N with exactly r overloaded rows, so this minimum is sharp in the independent-cap relaxation. That allocation is an integer demand vector; it is not a circuit construction. Use the actual sorted caps, allow everyone their baseline min(cap,20), and increase the rows with the largest excess until the total reaches N. For the lower bound the kernel verifies a dual threshold t: all demands sum to at most baseline + t times the overload count + sum(max(0,cap-20-t)). For each supplied profile, substituting r-1 still gives a total below N. Repeated equal capacities are compressed in the Lean source and expanded inside the theorem.

The integer replay outside Lean authenticates the circuit-to-profile association. We take the strongest floor and overload multiplicity independently over eligible certificates for each product. A separate comparison uses the prior uniform maximum-width estimate on exactly the same records. The original circuit exclusion is conditional on the stated fixed prefix and gate counts. The theorem about allocations requires the certified total and caps.

The first table encoding used long append expressions and exhausted Lean’s elaboration heartbeat budget. The final source expands run-length encoded lists with a typed helper. The mathematical statement and certificate inputs were retained.

Pinned Lean 4.36.0, repository checker at 28164b458838a782a295f813b2160036f737cbe7; verified checker, toolchain, manifest and definitions against upstream 176eaf79dcd4dff6712d02b6fb59cde9f9e2a05e. ACCEPTED (check): PEqualNP.Research.PlaneCase35Fourteen36Overload; axioms [Classical.choice, propext, Quot.sound]; kernel re-checked 2178 constants.

```text
group size, passed: [((1, True), 1), ((4, False), 15), ((4, True), 17)]
group size, passed: [((2, False), 4), ((2, True), 26)]
group size, passed: [((1, False), 1), ((1, True), 7)]
floor histogram [(20, 32), (21, 19)]
independent, dependent, union, maximal 4 0 4 1 76ad4923953cf229cc2a2d8feaae9e020903a74c332e478a075834a0a4d6942c
0x110010 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
independent/dependent/union/covered 226 55 238 238
floor [(20, 174), (21, 64)]
uniform-cap overload count [(1, 31), (2, 9), (3, 10), (4, 11), (5, 9), (6, 10), (7, 14), (8, 40), (9, 22), (10, 21), (11, 24), (12, 3), (13, 7), (15, 3), (16, 6), (17, 1), (18, 8), (19, 1), (20, 8)]
individual-cap overload count [(1, 31), (2, 9), (3, 10), (4, 11), (5, 9), (6, 10), (7, 14), (8, 36), (9, 18), (10, 20), (11, 25), (12, 11), (13, 4), (14, 3), (16, 3), (17, 6), (18, 1), (19, 8), (20, 1), (21, 8)]
products with strict improvement 59
distinct cap profiles 52
PlaneCase35Fourteen36Overload 95 verified source hashes
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(14,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-14-36-mask0-grouped-131.jsonl.gz [(20, 32), (21, 19)]
case35-h19-14-36-mask0-weighted-131.jsonl.gz [(20, 1)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (14, 36, 0) 2650 332381 0 0 0
ranks / sha256 11819 1bd5807a5fb9af99128f1c189a09d4cdac0be05c82764e7f1bddceed7cb41601
covered / residual / maximal 1629 956 845
mask / distinct / distinct missing / layouts missing 0 969 778 781
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (14, 36, 1) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2649 331883 9 59 7 60 36 076d336897ff5c1191940294f32390d3e617e26e8254b2d498d50aef48f2ce8c
survivors with marginal but no common-pool coverage 0
```

## Replay

From the research branch, the following census command replays all historical cases; this run extended the authenticated archive after checking the parent aggregate and successor.

```bash
timeout 900 bash <<'GROUPED'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-14-36-mask0-postmask-frontier-130.json.gz
h=f1cd2b09cb8a451584237038821f7a731a62bb320d3a54db3c62f747042a3309
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-14-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-131.jsonl.gz" --pair 14 36 --mask 0 >/tmp/disc131
python -u "$p" verify "$f" "$h" "$s-grouped-131.jsonl.gz" --pair 14 36 --mask 0 --output /tmp/left131.gz >/tmp/ver131
h=$(gzip -dc /tmp/left131.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left131.gz "$h" "$s-weighted-131.jsonl.gz" --pair 14 36 --mask 0 >/tmp/wgt131
python -u "$p" verify /tmp/left131.gz "$h" "$s-weighted-131.jsonl.gz" --pair 14 36 --mask 0 --output /tmp/last131.gz >/tmp/end131
GROUPED
OPENBLAS_NUM_THREADS=1 python research/order3_case35_fourteen36_overload.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fourteen36Overload.lean research/statements/PlaneCase35Fourteen36Overload.txt check
set -eu
r=research/results
s=$r/case35-h19-14-36-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-130.json.gz" "78031b212ef3fd3660126ac4206624fdb7f0c937964ddfccc6e8bd52b99a9710" 131 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --skip-empty --ledger "$s-grouped-131.jsonl.gz" --ledger "$s-weighted-131.jsonl.gz" >/tmp/all131
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 14 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit131.txt --solver "$CADICAL"
```

Uncompressed SHA-256

```text
235846b24f5d466363fb3a5d0331e0e97b03ba9f7c0807ebd59487b2da409dbb  case35-h19-14-36-mask0-grouped-131.jsonl.gz
62f4682b5e2a9262e7a6662555061752f761c86a172b4ffea222b5f10f1247ed  case35-h19-14-36-mask0-weighted-131.jsonl.gz
076d336897ff5c1191940294f32390d3e617e26e8254b2d498d50aef48f2ce8c  case35-h19-14-36-mask1-postmask-frontier-131.json.gz
1bd5807a5fb9af99128f1c189a09d4cdac0be05c82764e7f1bddceed7cb41601  case35-h19-postmask-ranks-131.json.gz
```
