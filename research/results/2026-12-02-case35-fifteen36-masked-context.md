# Checkpoint 140 · L-meta-2625 · left-guarded OR(15,36)

Parent 2ab361960eb2f08575e2ad9ec3ffd0bf53065e93. Export 2026-12-02T04:24:26.568Z at https://data.pequalnp.com/data/map/overview.3ad79177e98c.json marks this unit conjectural. Checked 185 fork heads, no open author PR, #7762 and #8170 merged with ACCEPTED feedback. Independent contribution, no lease held or modified.

Case 35. Fix the checkpoint 139 prefix through OR(12,42). Take (15 AND wire 32) OR 36, encoded as OR(34,36) because gate nine already produced wire 34. Exactly 19 AND gates read the guard, ten ordinary ANDs and at most 19 suffix ORs. The inherited sixth ordinary AND frontier contains 50 independent and 3 dependent products, 51 distinct, 36 maximal. Four workers, group width four with recursive bisection, 900 seconds combined wall limit. All 51 were excluded by replaying 17 integer certificates. The selected cover uses 16 fixed ledger/read choices. The strongest available floor is 20 OR gates for 29 products and 21 for 22. The weighted fallback was unused.

The separate SAT search used the same physical prefix with at least 19 guard reads and a 180-second budget. Its result appears below. The unrestricted 63-gate existence question remains unresolved.

Lean 4.36.0, project checker at 8107bd7567fb95beace18a8200901e8054d78065. ACCEPTED (check): PEqualNP.Research.PlaneCase35Fifteen36MaskedContext; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2169 constants. Verified 95 manifest source hashes. The standalone theorem transports the two input substitutions across every wire of a monotone circuit, increasing values weakly on the 52 positive rows and decreasing them weakly on negative rows. The generator independently decodes the table and compares its product set to the complete inherited frontier. The cost and coverage counts come from integer replay. Single-file branch head e676838530c51e9b92a8c415db216fa96ebfc43a, based on upstream 51a9316ebef9c6677b78d03318e5f608b1776cf1. Desk accepts PRs for its units and authorized cuts; this auxiliary lemma is on the fork.

## Results

```text
group size, passed: [((4, False), 5), ((4, True), 4)]
group size, passed: [((2, False), 3), ((2, True), 7)]
group size, passed: [((1, True), 6)]
floor histogram [(20, 7), (21, 10)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544

floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
minimum fixed ledger/read choices 16
block size / multiplicity [(1, 4), (2, 4), (3, 1), (4, 2), (5, 3), (6, 1), (7, 1)]
independent / dependent / distinct 50 3 51
source records / selected records / product floors 17 16 [(20, 29), (21, 22)]
case35-h19-15-36-mask1-grouped-140.jsonl.gz [(20, 7), (21, 10)]
case35-h19-15-36-mask1-weighted-140.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (19, 36, 1) 2646 331099 0 0 0
fresh (14, 19, 3) 2649 329697 0 0 0
fresh (16, 19, 3) 2649 329697 0 0 0
fresh (18, 19, 3) 2649 329697 0 0 0
fresh (19, 23, 3) 2649 329700 0 0 0
fresh (19, 42, 1) 2647 331358 0 0 0
fresh (19, 43, 1) 2646 331154 0 0 0
fresh (19, 44, 1) 2710 341629 0 0 0
fresh (36, 42, 0) 2648 331993 0 0 0
fresh (36, 43, 0) 2647 331849 0 0 0
fresh (36, 44, 0) 2648 331902 0 0 0
fresh (42, 43, 0) 2649 332204 0 0 0
fresh (43, 44, 0) 2650 332232 0 0 0
fresh (0, 19, 2) 2704 340472 0 0 0
fresh (1, 19, 2) 2703 340336 0 0 0
fresh (2, 19, 2) 2649 329697 0 0 0
fresh (3, 19, 2) 2706 340909 0 0 0
fresh (4, 19, 2) 2713 342337 0 0 0
fresh (5, 19, 2) 2713 342337 0 0 0
fresh (6, 19, 2) 2648 329538 0 0 0
fresh (8, 19, 2) 2713 342344 0 0 0
fresh (9, 19, 2) 2704 340538 0 0 0
fresh (10, 19, 2) 2713 342344 0 0 0
fresh (11, 19, 2) 2713 342344 0 0 0
fresh (13, 19, 2) 2711 341878 0 0 0
fresh (14, 19, 2) 2713 342344 0 0 0
fresh (15, 19, 2) 2709 341493 0 0 0
fresh (15, 19, 3) 2648 329548 0 0 0
fresh (16, 19, 2) 2713 342344 0 0 0
fresh (18, 19, 2) 2713 342344 0 0 0
fresh (19, 20, 1) 2707 341070 0 0 0
fresh (19, 21, 1) 2713 342337 0 0 0
fresh (19, 22, 1) 2713 342337 0 0 0
fresh (19, 23, 1) 2712 342115 0 0 0
fresh (19, 24, 1) 2706 340855 0 0 0
fresh (19, 25, 1) 2712 342115 0 0 0
fresh (19, 25, 3) 2649 329700 0 0 0
fresh (19, 26, 1) 2699 339407 0 0 0
fresh (19, 27, 1) 2702 340044 0 0 0
fresh (19, 30, 1) 2648 331608 0 0 0
fresh (19, 31, 1) 2648 331605 0 0 0
fresh (19, 33, 1) 2646 331138 0 0 0
fresh (19, 37, 1) 2647 331383 0 0 0
fresh (19, 38, 1) 2647 331383 0 0 0
fresh (0, 43, 0) 2646 331361 0 0 0
fresh (1, 43, 0) 2646 331397 0 0 0
fresh (2, 36, 0) 2649 331903 0 0 0
fresh (2, 43, 0) 2651 332303 0 0 0
fresh (3, 36, 0) 2646 331507 0 0 0
fresh (4, 36, 0) 2650 332381 0 0 0
fresh (4, 43, 0) 2652 332713 0 0 0
fresh (5, 36, 0) 2650 332381 0 0 0
fresh (5, 43, 0) 2652 332713 0 0 0
fresh (6, 36, 0) 2648 331658 0 0 0
fresh (6, 43, 0) 2650 332048 0 0 0
fresh (8, 36, 0) 2650 332381 0 0 0
fresh (8, 43, 0) 2652 332713 0 0 0
fresh (9, 36, 0) 2645 331300 0 0 0
fresh (10, 36, 0) 2650 332381 0 0 0
fresh (10, 43, 0) 2652 332713 0 0 0
fresh (11, 36, 0) 2650 332381 0 0 0
fresh (11, 43, 0) 2652 332713 0 0 0
fresh (13, 36, 0) 2648 331891 0 0 0
fresh (13, 42, 0) 2650 332250 0 0 0
fresh (13, 43, 0) 2650 332221 0 0 0
fresh (13, 44, 0) 2719 343562 0 0 0
fresh (14, 36, 0) 2650 332381 0 0 0
fresh (14, 36, 1) 2649 331883 0 0 0
fresh (14, 42, 0) 2652 332741 0 0 0
fresh (14, 42, 1) 2651 332339 0 0 0
fresh (14, 43, 0) 2652 332713 0 0 0
fresh (14, 43, 1) 2651 332287 0 0 0
fresh (14, 44, 0) 2721 344077 0 0 0
fresh (14, 44, 1) 2720 343677 0 0 0
fresh (15, 36, 0) 2647 331657 0 0 0
fresh (15, 36, 1) 2648 331646 0 0 0
ranks / sha256 12252 f1f09de6fcd0688c8b45b24117fa2b1b0000e24a35ef9148f56684085caa5490
covered / residual / maximal 1647 938 836
mask / distinct / distinct missing / layouts missing 0 969 768 771
mask / distinct / distinct missing / layouts missing 1 897 200 219
mask / distinct / distinct missing / layouts missing 2 669 160 199
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (15, 42, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2649 332012 35 222 35 222 111 b368f689639b6bd7d67eb043bb175d5c00f5364e957ba3ce615552b5efe0d560
survivors with marginal but no common-pool coverage 0
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(34,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
```

## Replay from the repository root

```bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-15-36-mask1-postmask-frontier-139.json.gz
h=1722407ecc2bff26437534aedc2a6f14a9f128a03a24a175ec5c077a017c13f9
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-15-36-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-140.jsonl.gz" --pair 15 36 --mask 1 >/tmp/disc140
python -u "$p" verify "$f" "$h" "$s-grouped-140.jsonl.gz" --pair 15 36 --mask 1 --output /tmp/left140.gz >/tmp/ver140
h=$(gzip -dc /tmp/left140.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left140.gz "$h" "$s-weighted-140.jsonl.gz" --pair 15 36 --mask 1 >/tmp/wgt140
python -u "$p" verify /tmp/left140.gz "$h" "$s-weighted-140.jsonl.gz" --pair 15 36 --mask 1 --output /tmp/last140.gz >/tmp/end140


OPENBLAS_NUM_THREADS=1 python research/order3_case35_signed_witness_table.py --checkpoint 140
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fifteen36MaskedContext.lean research/statements/PlaneCase35Fifteen36MaskedContext.txt check
set -eu
r=research/results
s=$r/case35-h19-15-36-mask1
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-139.json.gz" "14612ff4879a24c1fe42824363785a53d0ed80504d7c9c8a79ceee4efb72e741" 140 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --skip-empty --ledger "$s-grouped-140.jsonl.gz" --ledger "$s-weighted-140.jsonl.gz" >/tmp/all140


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 34 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit140.txt --solver "$CADICAL"
```
