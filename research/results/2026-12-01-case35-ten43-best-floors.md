# L-meta-2625 · checkpoint 124 · unguarded OR(10,43)

Parent 3e6bc343ea6ced5f3da3025119b8e63f05ecb70e. The project map generated at 2026-12-01T11:58:25.029Z lists L-meta-2625 as a conjecture. We reviewed the 169 fork branch heads and the open upstream PRs by seankim96 (none). Both #7762 and #8170 are merged with ACCEPTED feedback and no actionable changes. We worked on the open research question without taking a standard desk unit. No lease was acquired, renewed or released. The one-file fork contribution d44b88b4dc550e245852a906558c13afa53f76c3 proves an auxiliary research lemma, with no corresponding offered desk cut.

## Restricted circuit exclusion

Assume case 35, the prefix printed below ending in unguarded OR(10,43), exactly 19 AND gates reading wire 32, ten ordinary AND gates and a budget of at most 19 suffix OR gates. The preceding sixth-ordinary-AND frontier has 161 independent and 53 dependent products, one shared, 213 distinct products and 72 maximal representatives. Grouped discovery started with batches of four, bisected failed groups and used four workers. The 420-second wall budget covered discovery and replay. Integer checks on all 52 positive and 468 negative rows validated 36 certificates and left zero candidates. Of those certificates 21 give suffix OR floor 20 and 15 give floor 21. There were zero weighted fallback models. A separate SAT run retains the prefix, relaxes the guard-read condition to at least 19, and has 180 seconds. It returned UNKNOWN on 59 encoded rows with no decoded candidate. The unrestricted 63-gate question remains open.

## Preserving the strongest original floors

Index distinct products in increasing truth-column integer order. For each product take the lines of the 36-certificate ledger that supply it and attain the highest recorded floor for it. This gives the concrete 213-row donor matrix in both the theorem and its recorded statement. For any predicate selecting ledger lines, Lean proves that it hits all rows of this matrix if and only if it includes every line 1 through 36. Each of those lines has a product for which it is the only best witness. The sufficiency direction rules out empty rows. This certifies irredundancy for preserving the original per-product floors. The independent Python audit recomputes the donor sets directly from the positive-bit containment and negative-bit containment conditions, checks the Lean and statement literals and recomputes covers for the original and expanded ledgers. Lean verifies the finite matrix theorem; the circuit-to-matrix computation uses the integer verifier.

Pinned Lean 4.36.0 at base 28164b458838a782a295f813b2160036f737cbe7. Its checker, definition tree, dependency manifest and toolchain pin match observed upstream 783865c7b19e8b6e147191f2490ac0b7a719bd9e on the compared paths.

## Stronger certificates

Initially 164 products had best recorded floor 20 and 49 had floor 21. Search specifically for floor 21 by regrouping uncovered maximal products, bisecting below-target groups and removing newly covered products. Use deterministic negative-row order, then a second pass with shuffle seed 124. Each pass has a 420-second wall limit and three workers. A failed witness search gives no upper bound. In a separate pass on the 21 original floor-20 records, prioritize rows with the widest positive-flag packing when their live conflict degrees tie. Try both tie orders and the 129-row, middle and full cardinalities (when available), retaining the first checked improvement. This search has a 420-second wall limit and two workers. Both searches replay witnesses with the original integer checker. Additional certificate counts were [34, 1, 13] in execution order. The stage histograms below compare their impact without double-counting products. The best-donors archive records the product truth column, independent/dependent membership, original and final floors and all best one-based ledger lines, in grouped, weighted, target seed 0, target seed 124, then row-order ledger order. The census appends every validated new rank. Its 420-second incremental run uses monotonicity for previously closed columns. The reproduction command also checks historical columns from the parent rank archive.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35Ten43BestFloorSubcovers; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2153 constants
PlaneCase35Ten43BestFloorSubcovers 95 verified source hashes
floor histogram [(20, 21), (21, 15)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(10,43) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
First targeted search
initial products / groups 164 13
group outcomes / uncovered [((2, False), 1), ((4, False), 12)] 164
group outcomes / uncovered [((1, True), 2), ((2, False), 19), ((2, True), 5)] 129
group outcomes / uncovered [((1, False), 11), ((1, True), 27)] 59
Second targeted search
initial products / groups 59 3
group outcomes / uncovered [((3, False), 1), ((4, False), 2)] 59
group outcomes / uncovered [((1, False), 1), ((2, False), 5)] 59
group outcomes / uncovered [((1, False), 9), ((1, True), 1)] 55
Per-record packing trials (order sign, cardinality, checked floor)
1 [[1, 129, 20], [1, 139, 20], [1, 149, 20], [-1, 129, 20], [-1, 139, 20], [-1, 149, 20]] False
2 [[1, 129, 20], [1, 134, 20], [1, 139, 20], [-1, 129, 20], [-1, 134, 20], [-1, 139, 20]] False
3 [[1, 129, 20], [1, 134, 20], [1, 139, 20], [-1, 129, 20], [-1, 134, 20], [-1, 139, 20]] False
4 [[1, 129, 20], [1, 133, 20], [1, 137, 20], [-1, 129, 20], [-1, 133, 20], [-1, 137, 20]] False
5 [[1, 129, 20], [-1, 129, 20], [-1, 130, 20]] False
6 [[1, 129, 21]] True
7 [[1, 129, 21]] True
9 [[1, 129, 20], [1, 135, 20], [1, 142, 20], [-1, 129, 20], [-1, 135, 20], [-1, 142, 20]] False
12 [[1, 129, 21]] True
13 [[1, 129, 21]] True
14 [[1, 129, 20], [1, 136, 21]] True
15 [[1, 129, 21]] True
16 [[1, 129, 21]] True
17 [[1, 129, 20], [1, 137, 20], [1, 145, 21]] True
19 [[1, 129, 21]] True
20 [[1, 129, 20], [1, 139, 20], [1, 150, 21]] True
23 [[1, 129, 20], [-1, 129, 20]] False
24 [[1, 129, 21]] True
26 [[1, 129, 20], [1, 136, 20], [1, 143, 20], [-1, 129, 20], [-1, 136, 20], [-1, 143, 20]] False
27 [[1, 129, 21]] True
30 [[1, 129, 21]] True
candidate sets / overlap / distinct 161 53 1 213
original / new certificates 36 48
original / targeted / all floors [((20, 20, 20), 12), ((20, 20, 21), 43), ((20, 21, 21), 109), ((21, 21, 21), 49)]
best floor before and after [((20, 20), 12), ((20, 21), 152), ((21, 21), 49)]
minimum best-floor subcover 36 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
original floor 20 minimum cover 36 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
augmented best floors minimum cover 48 [1, 5, 8, 10, 11, 18, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 46, 47, 48, 49, 50, 51, 52, 55, 61, 62, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84]
case35-h19-10-43-mask0-grouped-124.jsonl.gz [(20, 21), (21, 15)]
case35-h19-10-43-mask0-weighted-124.jsonl.gz []
case35-h19-10-43-mask0-target21-seed0-124.jsonl.gz [(21, 34)]
case35-h19-10-43-mask0-target21-seed124-124.jsonl.gz [(21, 1)]
case35-h19-10-43-mask0-rows-124.jsonl.gz [(21, 13)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (10, 43, 0) 2652 332713 0 0 0
ranks / sha256 11231 645122f61e4d67076ca3335623c12eaf74a43c915f64baa014cbe2cc35d42e5e
covered / residual / maximal 1615 970 852
mask / distinct / distinct missing / layouts missing 0 969 792 795
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (11, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332381 154 187 57 235 114 49e57f90160f49a8f2d2ea2808ba3fe15a4a2f38c1b28025bee98f80beea595c
survivors with marginal but no common-pool coverage 0
```

## Focused replay on the last twelve products

The first three strengthening passes left 12 products, with five maximal representatives. On each of the 12 we build a separate dominating preload for that product and rerun the width-prioritized row order with the original verifier. This pass used two workers and a 300-second limit. Each positive result is independently checked again before archival. This bound is indexed by product: cases pruned before checkpoint 123 can still have floor 20. The final donor map appends the singleton records after the row-order ledger. Of the 213 distinct checkpoint-123 survivors, 209 now have strongest recorded floor 21. One-based row 201 has floor 22, and rows 2, 140 and 142 retain floor 20. The 93 validated records admit a minimum 50-record cover preserving every final floor. The same matrix was reconstructed twice and compared byte for byte.

```text
0x4000000280 [[1, 129, 20], [1, 136, 20], [1, 143, 20], [-1, 129, 20], [-1, 136, 20], [-1, 143, 20]] False
0x2880000000000000000000084a8000000000000000000000b08800000000000000000000000000000000000000000000000000000000021000004000000280 [[1, 129, 21]] True
0x298000000000002980000008ca8800000000000000000a30b18880000000000000000000000000000000000012a23344000000019311023100004000000280 [[1, 129, 21]] True
0x652d2000000000001500053541000000000000000126a02a4010000000000000000000000000000000000000105a504000093254b720000000000000010000280 [[1, 129, 21]] True
0x6c3fba00000000001ff90007fdbde980000000000037fa00ef7fdaa80000000000000000000000000000000000037efb7e400000007bf336ab900046080000280 [[1, 129, 20], [1, 139, 21]] True
0x6c3fba00000000001ff90007fdbde980000000000037fa00ef7fdaa800036000fed8000000000000000000003f7f7efb7e5e7b9efb7bf336ab900a440a0000280 [[1, 129, 20], [1, 141, 20], [1, 153, 20], [-1, 129, 20], [-1, 141, 20], [-1, 153, 20]] False
0x6c3fba00000000001ff90007fdbde980000000000037fa00ef7fdaa800037e20fedffe0380000000000000003f7ffffb7e5e7b9efbffff3fabf80a440a4080280 [[1, 129, 20], [1, 143, 20], [1, 158, 20], [-1, 129, 20], [-1, 143, 20], [-1, 158, 20]] False
0x6c3fbbd0000583dc5ff90007fdbde9ba0000785e8837fa00ef7fdaaed5000000000000000001c2000d84420000037efb7e400000007bf336ab900046080000280 [[1, 129, 21]] True
0x7f52d640000000000150005354100003a1772785ec92ea42a5090255000000000000000000000000000000000105a504000093254b720000000000000010000280 [[1, 129, 21]] True
0x7f52d64880804038c150005354300103a1772785ec92ea42a5090255251001e2000033602800040000da40600105ad14000093254b7a40cc900680000010000280 [[1, 129, 22]] True
0x8676fa8007000000015001ff54594e801a00000000126a1fe403f4880000000001bf000000000000000000000105a5040000936fdf720000221000000010000280 [[1, 129, 21]] True
0xff76fec007000000015001ff54594e83bb7f6785ec92ea5fe50bf6dd0000000001bf000000000000000000000105a5040000936fdf720000221000000010000280 [[1, 129, 21]] True
candidate sets / overlap / distinct 161 53 1 213
original / new certificates 36 57
original / targeted / all floors [((20, 20, 20), 3), ((20, 20, 21), 51), ((20, 20, 22), 1), ((20, 21, 21), 109), ((21, 21, 21), 49)]
best floor before and after [((20, 20), 3), ((20, 21), 160), ((20, 22), 1), ((21, 21), 49)]
minimum best-floor subcover 36 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
original floor 20 minimum cover 36 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
augmented best floors minimum cover 50 [1, 8, 10, 11, 18, 21, 22, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 46, 47, 48, 49, 50, 51, 52, 55, 61, 62, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 91]
case35-h19-10-43-mask0-grouped-124.jsonl.gz [(20, 21), (21, 15)]
case35-h19-10-43-mask0-weighted-124.jsonl.gz []
case35-h19-10-43-mask0-target21-seed0-124.jsonl.gz [(21, 34)]
case35-h19-10-43-mask0-target21-seed124-124.jsonl.gz [(21, 1)]
case35-h19-10-43-mask0-rows-124.jsonl.gz [(21, 13)]
case35-h19-10-43-mask0-singletons-124.jsonl.gz [(21, 8), (22, 1)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (10, 43, 0) 2652 332713 0 0 0
ranks / sha256 11240 2fe30dbf19d8c1682f69e3deb3a2e7176517b29eaa893dd0eea806ffb94dd49f
covered / residual / maximal 1615 970 852
mask / distinct / distinct missing / layouts missing 0 969 792 795
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (11, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332381 154 187 57 235 114 49e57f90160f49a8f2d2ea2808ba3fe15a4a2f38c1b28025bee98f80beea595c
survivors with marginal but no common-pool coverage 0
```

## Reproduction

From the research branch root with CADICAL set to the CaDiCaL executable, Python research dependencies installed, and the pinned Lean and Lake on PATH:

```bash
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 10 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit124.txt --solver "$CADICAL"

set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-10-43-mask0-postmask-frontier-123.json.gz
h=6b83cf3dfc75f053353ed42a85d650a0e64d16617d1cd3aa3aecde7cb003b0dc
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-10-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-124.jsonl.gz" --pair 10 43 --mask 0 >/tmp/disc124
python -u "$p" verify "$f" "$h" "$s-grouped-124.jsonl.gz" --pair 10 43 --mask 0 --output /tmp/left124.gz >/tmp/ver124
h=$(gzip -dc /tmp/left124.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left124.gz "$h" "$s-weighted-124.jsonl.gz" --pair 10 43 --mask 0 >/tmp/wgt124
python -u "$p" verify /tmp/left124.gz "$h" "$s-weighted-124.jsonl.gz" --pair 10 43 --mask 0 --output /tmp/last124.gz >/tmp/end124

set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
s=research/results/case35-h19-10-43-mask0
f=$s-postmask-frontier-123.json.gz
h=6b83cf3dfc75f053353ed42a85d650a0e64d16617d1cd3aa3aecde7cb003b0dc
prior=("$s-grouped-124.jsonl.gz" "$s-weighted-124.jsonl.gz")
for seed in 0 124; do
  out="$s-target21-seed$seed-124.jsonl.gz"
  timeout 420 python -u research/order3_case35_targeted_frontier.py "$f" "$h" "$out" "${prior[@]}" --case 10 43 0 --target 21 --seed "$seed" >/tmp/target124-"$seed"
  prior+=("$out")
done

set -eu
export OPENBLAS_NUM_THREADS=1
s=research/results/case35-h19-10-43-mask0
f=$s-grouped-124.jsonl.gz
h=$(gzip -dc "$f" | sha256sum | cut -d' ' -f1)
timeout 420 python -u research/order3_case35_weighted_row_order.py "$f" "$h" "$s-rows-124.jsonl.gz" >/tmp/rows124

python research/order3_case35_ten43_floor_audit.py --write-map
python research/order3_case35_ten43_floor_audit.py
timeout 300 python research/order3_case35_ten43_singletons.py
python research/order3_case35_ten43_floor_audit.py --singletons --write-map
python research/order3_case35_ten43_floor_audit.py --singletons
set -eu
r=research/results
s=$r/case35-h19-10-43-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-123.json.gz" "07f07b74c051b7e2469dc4e6d3f3bba3a079b2121df820579eb6ba3689c4ebd3" 124 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --skip-empty --ledger "$s-grouped-124.jsonl.gz" --ledger "$s-weighted-124.jsonl.gz" --ledger "$s-target21-seed0-124.jsonl.gz" --ledger "$s-target21-seed124-124.jsonl.gz" --ledger "$s-rows-124.jsonl.gz" --ledger "$s-singletons-124.jsonl.gz" >/tmp/finalcensus124
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Ten43BestFloorSubcovers.lean research/statements/PlaneCase35Ten43BestFloorSubcovers.txt check
```

Uncompressed archive SHA-256:

```text
6caa1c4692a7d7235952363fe828e99d64602e2686f5e38b1c8666c1c46b379b  case35-h19-10-43-mask0-best-donors-124.json.gz
cb3528be39f73ad04a48e5cfb203ebe62b117e833da3605d675149da527a02f6  case35-h19-10-43-mask0-best-donors-final-124.json.gz
bf5ca6e726f73142217c9f462384a550d46210d500214cb0e91512cde73a0dee  case35-h19-10-43-mask0-grouped-124.jsonl.gz
65b7ac9ce84451f20482106fb8c2710d85e545dabbad274e0b2c0a63bb1b8a4d  case35-h19-10-43-mask0-rows-124.jsonl.gz
1ef5dc28d80d23241a88a21cb1e094d4386cf687e1437144069f616103e2dd7c  case35-h19-10-43-mask0-singletons-124.jsonl.gz
f1967217481dd8c67dfa04259b33e0afb003395754b817b9a7595b0cc3715b73  case35-h19-10-43-mask0-target21-seed0-124.jsonl.gz
2ac5bcabaacae82a7ea402f6dc60b3a5ca67c6555d477bf9862e54cc9e76c36e  case35-h19-10-43-mask0-target21-seed124-124.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-10-43-mask0-weighted-124.jsonl.gz
49e57f90160f49a8f2d2ea2808ba3fe15a4a2f38c1b28025bee98f80beea595c  case35-h19-11-36-mask0-postmask-frontier-124.json.gz
2fe30dbf19d8c1682f69e3deb3a2e7176517b29eaa893dd0eea806ffb94dd49f  case35-h19-postmask-ranks-124.json.gz
```
