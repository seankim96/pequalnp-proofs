# Checkpoint 147 · L-meta-2625 · unmasked OR(16,36)

Parent 5acf6743bd315fad350adf254724e68ed79784d2. The [public map](https://data.pequalnp.com/data/map/overview.00d80ad643ff.json) generated 2026-12-02T12:02:52.069Z marks the assignment conjectural. Checked 192 fork heads. No open author PR. PRs #7762 and #8170 merged with ACCEPTED feedback and no requested changes. This independent subcase held no lease.

## Case and certificate

Case 35 with exactly 19 AND gates reading guard wire 32, ten ordinary AND gates and at most 19 suffix ORs. After the inherited AND(3,15) and OR(12,42), fix the next OR to the unmasked OR(16,36). The sixth ordinary AND census allows two more variable ORs in independent and dependent configurations. The parent frontier contains 118 independent and ten dependent products, with nine shared, hence 119 distinct products and 62 maximal representatives. Its uncompressed SHA-256 is 080a45e4c6a22e4a66f44f1b6f0d26d8bc85be5441dc311f1913fcfb3c5a81f7.

Four workers searched groups of up to four maximal products and bisected failed groups. Discovery, integer replay and weighted fallback had a combined 900-second wall limit. The 24 grouped certificates excluded every product; the fallback had no input. Selecting the strongest applicable cost floor for each product gives 82 products with floor 20, 32 with floor 21, and five with floor 22. All exceed the budget. The signed-dominance and cost replay establishes the restricted branch result. A fresh census seeded with the cumulative rank archive also yields zero remaining products for this column.

## Uniform reads under circuit composition

Within each of 24 blocks the proof fixes two reads from a single donor pool, one for the anchor and one that works for every assigned product in that block. For any monotone two-input-gate circuit, inserting the donor bits in the same two positions in its input list preserves signed dominance on every output wire: replacement can only increase the wire on positive tests and decrease it on negative tests. Inputs before, between and after these positions are arbitrary. Lean also checks that the concatenated lists have exactly 119 entries and no duplicates. A separate source decoder matches each encoded block to a replayed record, compares the exact set with the inherited frontier and checks every signed read on all 520 test rows. The circuit costs are reconstructed by integer replay; the Lean theorem checks the table floors and the transport property.

Among these 24 records, 23 suffice for exclusion at budget 19. Each of the 23 is forced by a product with no alternative record. Preserving the strongest available floor for every product forces all 24 records. An exact minimum-cover search independently recovers both counts. This minimality is relative to the supplied ledger.

A 180-second separate CaDiCaL run under the physical prefix allowed at least 19 guard reads. It ended UNKNOWN, 59 encoded rows and zero decoded candidates. The unrestricted 63-gate existence question remains open.

## Checker and replay

Pinned Lean 4.36.0; checker tree 8107bd7567fb95beace18a8200901e8054d78065. ACCEPTED (check): PEqualNP.Research.PlaneCase35Sixteen36CircuitCover; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2169 constants. Verified all 95 manifest source hashes and agreement of pinned definition sources with upstream 970ab9b42faad54e0c3d01bed99ee14d219e1e8b. Single-file fork head 2c5e26413859a0e084dbbf4fda06917f4d3c5230. No separate desk unit or authorized cut for this auxiliary statement.

```bash
timeout 900 bash -s <<'REPLAY'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-16-36-mask0-postmask-frontier-146.json.gz
h=080a45e4c6a22e4a66f44f1b6f0d26d8bc85be5441dc311f1913fcfb3c5a81f7
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-16-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-147.jsonl.gz" --pair 16 36 --mask 0 >/tmp/disc147
python -u "$p" verify "$f" "$h" "$s-grouped-147.jsonl.gz" --pair 16 36 --mask 0 --output /tmp/left147.gz >/tmp/ver147
h=$(gzip -dc /tmp/left147.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left147.gz "$h" "$s-weighted-147.jsonl.gz" --pair 16 36 --mask 0 >/tmp/wgt147
python -u "$p" verify /tmp/left147.gz "$h" "$s-weighted-147.jsonl.gz" --pair 16 36 --mask 0 --output /tmp/last147.gz >/tmp/end147

REPLAY
OPENBLAS_NUM_THREADS=1 python research/order3_case35_signed_witness_table.py --checkpoint 147
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Sixteen36CircuitCover.lean research/statements/PlaneCase35Sixteen36CircuitCover.txt check
set -eu
r=research/results
s=$r/case35-h19-16-36-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-146.json.gz" "151df36bdd51533af4e9d3d3556551041502691941150e4152112a52160cb201" 147 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --skip-empty --ledger "$s-grouped-147.jsonl.gz" >/tmp/all147


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 16 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit147.txt --solver "$CADICAL"
```

## Results and next frontier

```text
group size, passed: [((2, True), 1), ((4, False), 7), ((4, True), 8)]
group size, passed: [((2, False), 1), ((2, True), 13)]
group size, passed: [((1, True), 2)]
floor histogram [(20, 15), (21, 8), (22, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
private product positions (sorted frontier, one per record) [108, 103, 13, 16, 19, 22, 25, 28, 31, 98, 6, 96, 0, 110, 86, 36, 11, 3, 80, 60, 55, 5, 97, 1]
minimum fixed ledger/read choices 24
block size / multiplicity [(1, 1), (2, 3), (3, 2), (4, 5), (5, 3), (6, 6), (7, 2), (9, 1), (12, 1)]
forced and sufficient records for exclusion [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24]
independent / dependent / distinct 118 10 119
source records / selected records / product floors 24 24 [(20, 82), (21, 32), (22, 5)]
minimum records / individually forced 23 23 one-based selected [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24]
minimum records / individually forced 24 24 one-based selected [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(16,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-16-36-mask0-grouped-147.jsonl.gz [(20, 15), (21, 8), (22, 1)]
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
fresh (15, 42, 0) 2649 332012 0 0 0
fresh (15, 42, 1) 2650 332096 0 0 0
fresh (15, 43, 1) 2651 332243 0 0 0
fresh (15, 44, 0) 2717 343196 0 0 0
fresh (15, 44, 1) 2718 343282 0 0 0
fresh (16, 36, 0) 2650 332381 0 0 0
ranks / sha256 12560 57c7182df2961ba0fdd0bcb9bbf924ef7e95cca35dd409961964b664ad1231de
covered / residual / maximal 1659 926 830
mask / distinct / distinct missing / layouts missing 0 969 756 759
mask / distinct / distinct missing / layouts missing 1 897 196 212
mask / distinct / distinct missing / layouts missing 2 669 157 194
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (16, 36, 1) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2649 331883 7 43 5 44 32 407d4c4b9366bf4ba4ca56cd30adea2e49a2a58029b271eb293ebb516b21e0ca
survivors with marginal but no common-pool coverage 0
```
