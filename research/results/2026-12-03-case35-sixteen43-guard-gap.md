# Checkpoint 151 · L-meta-2625 · unmasked OR(16,43)

Parent 9c8d8735409c41ba08335a99fdda15098dc55f34. The [public map](https://data.pequalnp.com/data/map/overview.205d750c636e.json) generated 2026-12-02T16:22:35.067Z marks the target conjectural. The desk set it aside with three live reductions. No lease held. Inspected 196 fork heads and the author’s upstream PRs. #7762 and #8170 were merged with accepted checker feedback. No open author PR or actionable review change was identified.

## Restricted sixth ordinary AND census

In case 35 fix exactly 19 guard-reading ANDs, ten ordinary ANDs and a budget of 19 suffix ORs. Fix AND(3,15), OR(12,42), then the raw third OR column to OR(16,43). Include two further variable ORs in the independent and dependent configurations of the parent frontier. The initial 175 independent products and 25 dependent products gave 186 distinct products, 84 maximal. Four-worker grouped discovery and weighted fallback shared a 900-second wall budget, with groups of at most four and 12 seconds per weighted MILP call. Integer replay of 54 grouped certificates ruled out 178 products. Three weighted certificates cover the remaining eight products, including their three maximal elements. The strongest recorded OR floors were 20 for 113 products and 21 for 73. All exceeded 19. The cumulative rank replay independently left the fixed column empty.

The separate CaDiCaL run on the explicit physical prefix ending in OR(16,43) required at least 19 guard reads, all positive rows and seeded negative rows. Its 180-second search returned UNKNOWN with 59 encoded rows and zero decoded candidates. The certificate exclusion depends on the tighter structural and budget constraints above. The unrestricted 63-gate problem remains open.

## When target-specific mask choices can outperform one uniform choice

On a positive row a read must cover each true target bit. On a negative row any true read bit must be allowed by the target. For a fixed donor, each target may use the raw donor or its conjunction with a guard. Call a target unsafe to mask if it needs a positive bit outside the guard.

Assume the donor covers every target using a target-specific choice. Both uniform choices fail exactly when the donor accepts a negative row outside the guard on which some target is false, at least one target is unsafe to mask, and every unsafe target is true. The proof also constructs a donor for every such row: use the union of target bits on positive rows and accept only the witness on negative rows. The statement ranges over arbitrary row and target index types. It does not impose circuit realizability on the constructed donor.

The bitmask audit examined all 17,391 unordered pairs of the 186 frontier products and the fixed anchor. None admits a separating negative row. This also rules out a gap on any subfamily of these columns: from a separating row choose one unsafe target and one target rejecting that row. The rejecting target is safe and the two alone would exhibit a separating row in the pair census. Among the 58 distinct recorded donors, all 560 feasible donor/pair incidences admitted a uniform choice. As a positive control, enumerated all 14,336 configurations on three rows (all partitions, guards, distinct unordered target pairs and donors). Direct reads found 108 flexible-only incidences across 78 separating pair/guard/partition combinations, with exact agreement on every configuration. The first example in integer bitmasks was positive mask 1, guard 0, targets 0 and 3, donor 3. The finite audit is separate from the general Lean theorem and the certificate replay.

Lean 4.36.0, checker checkout 8107bd7567fb95beace18a8200901e8054d78065. ACCEPTED (check): PEqualNP.Research.PlaneUniformGuardGapRow; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 2153 constants. Verified 95 manifest source hashes and compared the definition files with upstream cc470ceea2fe1c85aa15b0262391c6c614c252f0. Single-file fork commit 608f49ad442e9239d644a1765df2c15e0f13100a. This auxiliary theorem is not a desk cut or a proof of the full lower bound.

## Reproduction

Run from the cumulative branch in the pinned environment.

```bash
timeout 900 bash -s <<'REPLAY'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-16-43-mask0-postmask-frontier-150.json.gz
h=11736c0dd2927d6f7d3bb3bfdb39e6be76d0610656344f0877c3793a82202314
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-16-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-151.jsonl.gz" --pair 16 43 --mask 0 >/tmp/disc151
python -u "$p" verify "$f" "$h" "$s-grouped-151.jsonl.gz" --pair 16 43 --mask 0 --output /tmp/left151.gz >/tmp/ver151
h=$(gzip -dc /tmp/left151.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left151.gz "$h" "$s-weighted-151.jsonl.gz" --pair 16 43 --mask 0 >/tmp/wgt151
python -u "$p" verify /tmp/left151.gz "$h" "$s-weighted-151.jsonl.gz" --pair 16 43 --mask 0 --output /tmp/last151.gz >/tmp/end151

REPLAY
OPENBLAS_NUM_THREADS=1 python research/order3_case35_pruning_audit.py research/results/case35-h19-16-43-mask0-postmask-frontier-150.json.gz 11736c0dd2927d6f7d3bb3bfdb39e6be76d0610656344f0877c3793a82202314 research/results/case35-h19-16-43-mask0-{grouped,weighted}-151.jsonl.gz
OPENBLAS_NUM_THREADS=1 python research/order3_uniform_guard_gap_rows.py research/results/case35-h19-16-43-mask0-postmask-frontier-150.json.gz 11736c0dd2927d6f7d3bb3bfdb39e6be76d0610656344f0877c3793a82202314 research/results/case35-h19-16-43-mask0-{grouped,weighted}-151.jsonl.gz
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneUniformGuardGapRow.lean research/statements/PlaneUniformGuardGapRow.txt check
set -eu
r=research/results
s=$r/case35-h19-16-43-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-150.json.gz" "b6a8adb546e516867281b1c154d57242e77c0bcf4f983e8f07cb1227a92652c9" 151 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --skip-empty --ledger "$s-grouped-151.jsonl.gz" --ledger "$s-weighted-151.jsonl.gz" >/tmp/all151


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 16 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit151.txt --solver "$CADICAL"
```

## Replay and next frontier

```text
group size, passed: [((4, False), 18), ((4, True), 3)]
group size, passed: [((2, False), 18), ((2, True), 18)]
group size, passed: [((1, False), 3), ((1, True), 33)]
floor histogram [(20, 27), (21, 27)]
independent, dependent, union, maximal 8 0 8 3 b800de68d9b26ed246a2c29deb8e93895138c6d159964e3d105bde085b5afe06
0x30001200 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0x36000fed8000000000000000000003f7c0000001e7b9efb00000000000000030009200 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0x808c0000020119100024c0210260801801200004041210124001980800800018020004210000000608800000010005200 MILP statuses [(129, -8, 0)] floor 20
floor histogram [(20, 3)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
banks / source routes 57 2565
(hops, final guard bit) / routes [((0, False), 2248), ((1, False), 201), ((1, True), 114), ((2, False), 2)]
best supplied floors (0 = unresolved) [(20, 113), (21, 73)]
columns / distinct recorded donors 187 58
pairs 17391
pairs admitting a separating donor 0
flexible donor/pair incidences 560
flexible-only donor/pair incidences 0
first canonical example (targets, negative row index, donor) None
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(16,43) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
fresh (16, 42, 1) 2651 332339 0 0 0
fresh (16, 43, 0) 2652 332713 0 0 0
ranks / sha256 12788 81853a15fbc93588eff3d4786422336e53ec59807146bb8b635c6321c1199d3c
covered / residual / maximal 1667 918 826
mask / distinct / distinct missing / layouts missing 0 969 752 755
mask / distinct / distinct missing / layouts missing 1 897 193 209
mask / distinct / distinct missing / layouts missing 2 669 156 193
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (16, 43, 1) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2651 332287 4 65 4 65 35 323c36c77672ee75078a5bc236a3f0cd5683cf3526f18399155603fd0e0f62c8
survivors with marginal but no common-pool coverage 0
```
