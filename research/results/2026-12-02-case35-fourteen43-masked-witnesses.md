# Checkpoint 136 · L-meta-2625 · masked OR(14,43)

Parent 8aed3f0377f2448c79f2085f080f17dfdf9f3228. December 2 public export (timestamp, status code, source): 2026-12-02T00:24:36.393Z j https://data.pequalnp.com/data/map/overview.c6937bf2429b.json. Existing PRs #7762 and #8170 are merged with accepted checks, no requests pending, no open author PR. Inspected 181 fork heads. No desk lease acquired or changed for this independent branch. No upstream PR for this non-desk-unit lemma. Single-file fork commit 72aa7dba656e4fcbd155c2d4b9c3b3e7bd6a635b.

## Case and verdict

Case 35, exactly 19 guard-reading AND gates, ten ordinary ANDs, suffix budget at most 19 ORs. With the inherited prefix ending at OR(12,42), the next normalized OR column is (wire 14 AND guard 32) OR wire 43. The authenticated sixth ordinary AND frontier has 69 independent products and three dependent ones, all three shared; 32 maximal products. Grouped discovery and integer replay (4 workers, initial width 4, 900s outer budget) excluded all 69 products. The weighted fallback (12s per objective) was unused. Floors 20 and 21 exclude the branch at budget 19. Separately, direct CaDiCaL at size 63 with at least 19 guard reads was given 180s, fixing AND(14,32) followed by OR(43,45). The unrestricted 63-gate lower bound remains open.

## Lean statement

For every block of products the theorem chooses the same two reads from a single four-choice donor pool. For every product in that block, row index and monotone two-input Boolean function, the substituted evaluation is at least the original on positive rows and at most the original on negative rows. The statement additionally checks the recorded floor labels are at least 20. Cost certificates and the completeness of enumeration are checked with integer replay in Python. The Lean statement by itself does not prove those cost labels.

Lean 4.36.0, repository checker at 8e640213c2f71b19d6b410c159192906ad263aed. ACCEPTED (check): PEqualNP.Research.PlaneCase35Fourteen43MaskedWitnesses; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 2157 constants. Recomputed 95 manifest hashes against sources.

```text
group size, passed: [((4, False), 3), ((4, True), 5)]
group size, passed: [((2, True), 6)]
floor histogram [(20, 9), (21, 2)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
private product positions (sorted frontier, one per record) [25, 6, 0, 15, 18, 10, 4, 8, 9, 21, 22]
minimum fixed ledger/read choices 11
block size / multiplicity [(2, 2), (3, 1), (4, 2), (5, 1), (7, 1), (8, 1), (10, 1), (12, 2)]
independent / dependent / distinct 69 3 69
source records / selected records / product floors 11 11 [(20, 65), (21, 4)]
case35-h19-14-43-mask1-grouped-136.jsonl.gz [(20, 9), (21, 2)]
case35-h19-14-43-mask1-weighted-136.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (14, 43, 1) 2651 332287 0 0 0
ranks / sha256 11979 5358b9dab7e04cfd9a37e60c4541cff6c19c67316380d4c5d21468dc8363603a
covered / residual / maximal 1639 946 840
mask / distinct / distinct missing / layouts missing 0 969 774 777
mask / distinct / distinct missing / layouts missing 1 897 203 223
mask / distinct / distinct missing / layouts missing 2 669 162 201
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (14, 44, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2721 344077 618 466 233 648 344 65a4e60472ce243635ecccdcc6ba6d74934e6a32948f16a58cce7bfe1754c7b7
survivors with marginal but no common-pool coverage 0
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(14,32) then OR(43,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
```

## Replay from the cumulative branch

```bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-14-43-mask1-postmask-frontier-135.json.gz
h=444dc5206535c4ab98a77d8d5095243d1bbfbde7709fcd036b1ebfb6322c177a
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-14-43-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-136.jsonl.gz" --pair 14 43 --mask 1 >/tmp/disc136
python -u "$p" verify "$f" "$h" "$s-grouped-136.jsonl.gz" --pair 14 43 --mask 1 --output /tmp/left136.gz >/tmp/ver136
h=$(gzip -dc /tmp/left136.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left136.gz "$h" "$s-weighted-136.jsonl.gz" --pair 14 43 --mask 1 >/tmp/wgt136
python -u "$p" verify /tmp/left136.gz "$h" "$s-weighted-136.jsonl.gz" --pair 14 43 --mask 1 --output /tmp/last136.gz >/tmp/end136
OPENBLAS_NUM_THREADS=1 python research/order3_case35_signed_witness_table.py --checkpoint 136
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fourteen43MaskedWitnesses.lean research/statements/PlaneCase35Fourteen43MaskedWitnesses.txt check
set -eu
r=research/results
s=$r/case35-h19-14-43-mask1
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-135.json.gz" "4d840cf28377f291d7dc5310b12dd437707f28e73ace1904bf1dc64c59c7aa17" 136 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --skip-empty --ledger "$s-grouped-136.jsonl.gz" --ledger "$s-weighted-136.jsonl.gz" >/tmp/all136
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 14 32 --after-fifteen OR 43 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit136.txt --solver "$CADICAL"
```
