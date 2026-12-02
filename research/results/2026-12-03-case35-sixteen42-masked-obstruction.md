# Checkpoint 150 · L-meta-2625 · left-masked OR(16,42)

Parent 95196b8b1f5396048790b21f18a432a6cdedee88. The [public map](https://data.pequalnp.com/data/map/overview.1763d59c5ed9.json) generated 2026-12-02T15:25:23.160Z marks the target conjectural. The desk set it aside with three live reductions. No lease held. Inspected 195 fork heads and the author's upstream PRs. No open author PRs. #7762 and #8170 are merged with accepted checker feedback and no requested changes.

## Restricted sixth ordinary AND census

Within case 35 fix exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 suffix ORs. After AND(3,15) and OR(12,42), set the third OR column to (wire 16 AND guard wire 32) OR wire 42. Include two additional variable ORs in independent and dependent configurations. The incoming frontier has 81 independent products, two dependent products (both shared), and 51 maximal products. Twenty grouped certificates eliminated 79 distinct products. One weighted certificate eliminated the remaining two. Discovery and replay shared a 900-second wall budget with four workers, recursive grouping up to four targets, and 12 seconds per weighted MILP solve. The weighted witness passed integer replay. The strongest floors found assign at least 20 suffix ORs to 60 products and at least 21 to 21 products. A new census seeded with the augmented ranks leaves zero products for the column.

The physical 63-gate search tightened the prefix to AND(16,32) at wire 45 followed by OR(42,45), used at least 19 guard reads, all positives and seeded negatives. Its 180-second CaDiCaL budget ended UNKNOWN with 59 encoded rows and zero decoded candidates. The unrestricted 63-gate question remains open.

## A sharp bound for uniform guarded reads

For a list of k donor columns, a single uniform read chooses one donor and either uses it directly or ANDs it with a common guard. It must dominate all target columns on signed rows, with the same donor and mask for the entire family. If every such read fails, a subfamily of at most k+1 targets already witnesses failure. When every target's positive bits lie inside the guard, masking only improves a successful raw read, so one counterexample per masked donor suffices. Otherwise one target forbids masking for all donors, and one more counterexample per raw donor suffices.

The bound is sharp for every positive k. The constructed family has one positive row, a guard that is always false, and k donors, each true on the positive row and on its own negative row. A special target forces the positive bit, disabling masked reads. Each of k further targets forbids one donor's negative row. Removing the special target makes a masked read succeed; removing any other target makes the matching raw donor succeed. The theorem proves both the small-witness bound and the irredundant example in Lean. This is a statement about a single read. The anchor and product in a two-preload cost certificate may use different reads.

The accompanying Python audit enumerates distinct four-bit read signatures in each of the 21 two-donor records, first over the products and then with the fixed anchor included. Output counts are minimal sets of signatures summed across records, not counts of product subsets. The integer OR floors above are independently replayed by the project research scripts.

Lean 4.36.0; checker checkout 8107bd7567fb95beace18a8200901e8054d78065. ACCEPTED (check): PEqualNP.Research.PlaneUniformGuardObstruction; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2156 constants. Verified 95 manifest source hashes and compared definition sources with upstream 489fc3657de14d6674a6c5f412a4b5060272ee5c. Single-file fork commit 1bb6ad9b532b5db9bad2ac17586b4059914244ba. This is an auxiliary research theorem; there is no matching desk assignment for it.

## Reproduction

Run in the pinned environment from the cumulative branch.

```bash
timeout 900 bash -s <<'REPLAY'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-16-42-mask1-postmask-frontier-149.json.gz
h=6c6ee86e423c962669f4232bdcc57c6c87ea1684746143c703711dd2bc3de912
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-16-42-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-150.jsonl.gz" --pair 16 42 --mask 1 >/tmp/disc150
python -u "$p" verify "$f" "$h" "$s-grouped-150.jsonl.gz" --pair 16 42 --mask 1 --output /tmp/left150.gz >/tmp/ver150
h=$(gzip -dc /tmp/left150.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left150.gz "$h" "$s-weighted-150.jsonl.gz" --pair 16 42 --mask 1 >/tmp/wgt150
python -u "$p" verify /tmp/left150.gz "$h" "$s-weighted-150.jsonl.gz" --pair 16 42 --mask 1 --output /tmp/last150.gz >/tmp/end150

REPLAY
OPENBLAS_NUM_THREADS=1 python research/order3_case35_pruning_audit.py research/results/case35-h19-16-42-mask1-postmask-frontier-149.json.gz 6c6ee86e423c962669f4232bdcc57c6c87ea1684746143c703711dd2bc3de912 research/results/case35-h19-16-42-mask1-{grouped,weighted}-150.jsonl.gz
OPENBLAS_NUM_THREADS=1 python research/order3_uniform_guard_cores.py research/results/case35-h19-16-42-mask1-postmask-frontier-149.json.gz 6c6ee86e423c962669f4232bdcc57c6c87ea1684746143c703711dd2bc3de912 research/results/case35-h19-16-42-mask1-{grouped,weighted}-150.jsonl.gz
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneUniformGuardObstruction.lean research/statements/PlaneUniformGuardObstruction.txt check
set -eu
r=research/results
s=$r/case35-h19-16-42-mask1
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-149.json.gz" "ca65b5992e59354d3a79efd496a18a2b6bf60c4fade9e54fe6953a141918aa7c" 150 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --skip-empty --ledger "$s-grouped-150.jsonl.gz" --ledger "$s-weighted-150.jsonl.gz" >/tmp/all150


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 16 32 --after-fifteen OR 42 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit150.txt --solver "$CADICAL"
```

## Replay and next frontier

```text
group size, passed: [((3, False), 1), ((4, False), 6), ((4, True), 6)]
group size, passed: [((1, True), 1), ((2, False), 1), ((2, True), 12)]
group size, passed: [((1, False), 1), ((1, True), 1)]
floor histogram [(20, 14), (21, 6)]
independent, dependent, union, maximal 2 0 2 1 6120f27ed5d9d4c9dad72170452168b0d4b92899e3975609ecdbc75b3f086d58
0x808c0000020119100024c0210260801801200004041210124001980800800018020004210000000608800000030005000 MILP statuses [(129, -8, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
banks / source routes 21 945
(hops, final guard bit) / routes [((0, False), 839), ((1, False), 64), ((1, True), 42)]
best supplied floors (0 = unresolved) [(20, 60), (21, 21)]
products only
minimal signature sets by size (summed over records) [(1, 21)]
first size-three witness (record, option masks, columns) None
products plus fixed AND(3,15) anchor
minimal signature sets by size (summed over records) [(1, 21), (2, 21)]
first size-three witness (record, option masks, columns) None
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(16,32) then OR(42,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
fresh (16, 42, 0) 2652 332741 0 0 0
fresh (16, 42, 1) 2651 332339 0 0 0
ranks / sha256 12731 b6a8adb546e516867281b1c154d57242e77c0bcf4f983e8f07cb1227a92652c9
covered / residual / maximal 1665 920 827
mask / distinct / distinct missing / layouts missing 0 969 754 757
mask / distinct / distinct missing / layouts missing 1 897 193 209
mask / distinct / distinct missing / layouts missing 2 669 156 193
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (16, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332713 49 175 25 186 84 11736c0dd2927d6f7d3bb3bfdb39e6be76d0610656344f0877c3793a82202314
survivors with marginal but no common-pool coverage 0
```
