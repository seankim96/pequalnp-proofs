# L-meta-2625, checkpoint 125 — unmasked OR(11,36)

The project map generated at 2026-12-01T13:26:46.287Z lists 2625 as a conjecture. The fork's research head was 66421fe5f38d531ffcdb8d65757e63677cc54ea2, later than the supplied 54ac8ba7 checkpoint. We checked 170 fork branch heads, including prepared contribution branches. No open upstream PR was found for seankim96. Upstream PRs #7762 and #8170 were already merged with ACCEPTED intake and no actionable requests. This independent subcase has no desk lease or posted reduction. No lease was taken, renewed or released.

## Conditional exclusion

Case 35, exactly 19 ANDs reading wire 32 and ten ordinary ANDs, with at most 19 suffix ORs. Follow the existing sixth-ordinary-AND reduction with the third OR fixed at OR(11,36), mask 0. The parent frontier contains 187 independent and 57 dependent products, with nine in common, 235 distinct truth columns and 114 maximal representatives. The search grouped at most four maximal columns under a shared preload envelope and bisected failed batches. Discovery plus integer replay had a 420-second wall limit. All 52 witness records passed the integer verifier on the 52 positive and 468 negative tests. 29 witness records give a suffix OR floor of 20 and 23 give 21. The union has zero uncovered products. The weighted fallback ledger is empty.

The separate 180-second CaDiCaL run used the same physical prefix, the operator and shared-guard budgets, all positive tests and five negative seeds, and relaxed the guard reads to at least 19. It returned UNKNOWN with 59 encoded rows and zero decoded candidates. These computations leave the unrestricted 63-gate question open.

## Finite Lean result and certificate strengthening

In increasing truth-column order, for each product retain all original ledger lines attaining its best certified floor. For any predicate selecting original ledger lines, the Lean theorem proves it intersects every row exactly when it selects all 52 lines. Each line has a singleton witness row. This is an irredundancy theorem for the recorded best-floor matrix. The association with circuit products is checked separately, by reconstructing the matrix directly from the signed positive/negative bit containment conditions. The audit compares both Lean literals (source and reference statement), and replays the expanded catalogue.

One-file fork commit a666b4272698dbfaae1587a711b1c4a183d2fc5c. Official Lean 4.36.0, checker base 28164b458838a782a295f813b2160036f737cbe7. The checker, pinned toolchain, package manifest and project definitions were unchanged in the observed upstream head 534ef36227fbd79b526d7bb7fe7cbdf27833e929. Local checker ran in check mode against the recorded research statement. Result ACCEPTED. PlaneCase35Eleven36BestFloorSubcovers 95 verified source hashes. The remote comparison against its base contains only the 83-line Lean file. The research lemma does not match a posted desk unit.

We targeted floor 21 at most 420 seconds per seed (0, then 125). A second method used width-first priorities on negative row ties (two workers, 420 seconds). A new fixed-cardinality method tries introducing one row into a compatible family of 129 negatives, replacing up to three conflicts and greedily repairing the cardinality. It accepts only strict total packing-width improvements during discovery. Every admitted certificate is rechecked by the original integer verifier. Two workers, 420 seconds. The local exchange algorithm passed 156 generated finite-graph checks for cardinality, compatibility and nondecreasing packing width. Failed strengthening attempts imply no upper bound.

rows: first pass hit the 420-second wall limit; unfinished trials were UNKNOWN at cutoff. Replay used a separate 600-second limit for positive and unfinished lines and reconstructed the checked ledger. rows replayed lines [8, 11, 12, 13, 15, 18, 23, 26, 28, 40, 41, 42, 45, 48, 51] verified emitted lines [8, 11, 12, 13, 15, 18, 23, 26, 28, 40, 41, 45, 51]
exchange: first pass hit the 420-second wall limit; unfinished trials were UNKNOWN at cutoff. Replay used a separate 600-second limit for positive and unfinished lines and reconstructed the checked ledger. exchange replayed lines [11, 12, 15, 23, 26, 29, 31, 39, 40, 41, 42, 45, 48, 51] verified emitted lines [11, 12, 15, 23, 26, 45, 51]

```text
initial products / groups 134 17
group outcomes / uncovered [((3, False), 1), ((4, False), 16)] 134
group outcomes / uncovered [((1, True), 1), ((2, False), 23), ((2, True), 10)] 92
group outcomes / uncovered [((1, False), 9), ((1, True), 36)] 46
initial products / groups 46 3
group outcomes / uncovered [((1, False), 1), ((4, False), 2)] 46
group outcomes / uncovered [((2, False), 4)] 46
group outcomes / uncovered [((1, False), 7), ((1, True), 1)] 45
First-pass exchange log (original line, rechecked floor, improvement)
2 20 False
5 20 False
6 20 False
7 20 False
8 20 False
9 20 False
10 20 False
11 21 True
12 21 True
13 20 False
15 21 True
16 20 False
17 20 False
18 20 False
19 20 False
21 20 False
23 21 True
24 20 False
26 21 True
28 20 False
candidate sets / overlap / distinct 187 57 9 235
original / new certificates 52 68
original / targeted / row order / all floors [((20, 20, 20, 20), 13), ((20, 20, 21, 21), 32), ((20, 21, 21, 21), 89), ((21, 21, 21, 21), 101)]
best floor before and after [((20, 20), 13), ((20, 21), 121), ((21, 21), 101)]
minimum best-floor subcover 52 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]
original floor 20 minimum cover 51 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52]
augmented best floors minimum cover 68 [1, 3, 4, 14, 20, 22, 25, 27, 30, 32, 33, 34, 35, 36, 37, 38, 42, 43, 44, 46, 48, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 71, 72, 73, 74, 75, 76, 77, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112]
case35-h19-11-36-mask0-grouped-125.jsonl.gz [(20, 29), (21, 23)]
case35-h19-11-36-mask0-weighted-125.jsonl.gz []
case35-h19-11-36-mask0-target21-seed0-125.jsonl.gz [(21, 47)]
case35-h19-11-36-mask0-target21-seed125-125.jsonl.gz [(21, 1)]
case35-h19-11-36-mask0-rows-125.jsonl.gz [(21, 13)]
case35-h19-11-36-mask0-exchange-125.jsonl.gz [(21, 7)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (11, 36, 0) 2650 332381 0 0 0
ranks / sha256 11360 11eb119357d2952ba3853bec494a88d4549837b6c52aaca7f589398fd86d1695
covered / residual / maximal 1617 968 851
mask / distinct / distinct missing / layouts missing 0 969 790 793
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (11, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332713 105 183 28 211 82 116279d37d1e008fd80ae55b27a9ba78e57b76659de15788d4e62af7aea5f3ab
survivors with marginal but no common-pool coverage 0
```

The final strongest recorded floors are 20 for 13 products and 21 for 222. Of the 134 products initially at floor 20, 89 improved in the targeted passes and another 32 improved in the width-prioritized pass. The seven verified row-exchange witnesses are alternatives; their inclusion did not raise any further per-product maximum. The original floor-20 exclusion needs only 51 of the 52 original records. Preserving the original individual maxima needs all 52. Among all 120 records, 68 suffice to preserve the strengthened individual maxima.

## Reproduction

Run from the research checkout; use the repository's pinned Lean environment for the checker and CaDiCaL. The last census command below rechecks all historical cases; the session used its incremental equivalent after authenticating the parent rank archive, the parent's 1615/970/852 counts and its successor. The width and exchange reproduction commands allow extra wall time to recompute every trial directly. Group discovery and final replay agree on the zero residue.

```bash
timeout 420 bash <<'GROUPED'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-11-36-mask0-postmask-frontier-124.json.gz
h=49e57f90160f49a8f2d2ea2808ba3fe15a4a2f38c1b28025bee98f80beea595c
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-11-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-125.jsonl.gz" --pair 11 36 --mask 0 >/tmp/disc125
python -u "$p" verify "$f" "$h" "$s-grouped-125.jsonl.gz" --pair 11 36 --mask 0 --output /tmp/left125.gz >/tmp/ver125
h=$(gzip -dc /tmp/left125.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left125.gz "$h" "$s-weighted-125.jsonl.gz" --pair 11 36 --mask 0 >/tmp/wgt125
python -u "$p" verify /tmp/left125.gz "$h" "$s-weighted-125.jsonl.gz" --pair 11 36 --mask 0 --output /tmp/last125.gz >/tmp/end125
GROUPED
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
s=research/results/case35-h19-11-36-mask0
f=$s-postmask-frontier-124.json.gz
h=49e57f90160f49a8f2d2ea2808ba3fe15a4a2f38c1b28025bee98f80beea595c
prior=("$s-grouped-125.jsonl.gz" "$s-weighted-125.jsonl.gz")
for seed in 0 125; do
  out="$s-target21-seed$seed-125.jsonl.gz"
  timeout 420 python -u research/order3_case35_targeted_frontier.py "$f" "$h" "$out" "${prior[@]}" --case 11 36 0 --target 21 --seed "$seed" >/tmp/target125-"$seed"
  prior+=("$out")
done
set -eu
export OPENBLAS_NUM_THREADS=1
s=research/results/case35-h19-11-36-mask0
f=$s-grouped-125.jsonl.gz
h=$(gzip -dc "$f" | sha256sum | cut -d' ' -f1)
timeout 1200 python -u research/order3_case35_weighted_row_order.py "$f" "$h" "$s-rows-125.jsonl.gz" >/tmp/rows125
set -eu
export OPENBLAS_NUM_THREADS=1
s=research/results/case35-h19-11-36-mask0
f=$s-grouped-125.jsonl.gz
h=$(gzip -dc "$f" | sha256sum | cut -d' ' -f1)
timeout 1200 python research/order3_case35_exchange_packing_rows.py "$f" "$h" "$s-exchange-125.jsonl.gz" >/tmp/exchange125
python research/order3_case35_ten43_floor_audit.py --checkpoint 125 --write-map
python research/order3_case35_ten43_floor_audit.py --checkpoint 125
set -eu
r=research/results
s=$r/case35-h19-11-36-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-124.json.gz" "2fe30dbf19d8c1682f69e3deb3a2e7176517b29eaa893dd0eea806ffb94dd49f" 125 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --skip-empty --ledger "$s-grouped-125.jsonl.gz" --ledger "$s-weighted-125.jsonl.gz" --ledger "$s-target21-seed0-125.jsonl.gz" --ledger "$s-target21-seed125-125.jsonl.gz" --ledger "$s-rows-125.jsonl.gz" --ledger "$s-exchange-125.jsonl.gz" >/tmp/all125
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 11 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit125.txt --solver "$CADICAL"
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Eleven36BestFloorSubcovers.lean research/statements/PlaneCase35Eleven36BestFloorSubcovers.txt check
```

Uncompressed archive SHA-256

```text
4f0592ca08be152ddb50945e5bdd8ad18da570645af0e8e42ec29e5ba8f4646e  case35-h19-11-36-mask0-best-donors-125.json.gz
cab0b490de745df0212af64fd1e588e0fb9bc101c254e3524d9aa045d37479f0  case35-h19-11-36-mask0-exchange-125.jsonl.gz
f86d862af01a3780b169a69dcbadbad6d65e38429c07e7846974f0604329fbe9  case35-h19-11-36-mask0-grouped-125.jsonl.gz
cddb949815458b65d6c2e58cfb1450b3b8e63bd2243ef039eca0e7bf7ffb80ce  case35-h19-11-36-mask0-rows-125.jsonl.gz
9462b5ec2ceae5c92929178c0167bccfe5bad3297b34b961beaaf57231f33983  case35-h19-11-36-mask0-target21-seed0-125.jsonl.gz
6c7400b35bc37124aec459f4f180086b6c7a3a39dc1bc253cc84220ee55f9cc3  case35-h19-11-36-mask0-target21-seed125-125.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-11-36-mask0-weighted-125.jsonl.gz
116279d37d1e008fd80ae55b27a9ba78e57b76659de15788d4e62af7aea5f3ab  case35-h19-11-43-mask0-postmask-frontier-125.json.gz
11eb119357d2952ba3853bec494a88d4549837b6c52aaca7f589398fd86d1695  case35-h19-postmask-ranks-125.json.gz
```
