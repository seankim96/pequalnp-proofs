# Checkpoint 148 · L-meta-2625 · left-masked OR(16,36)

Resume from 19497c2c97086449ef49d28378ff80a5dc22de11. The [map](https://data.pequalnp.com/data/map/overview.3361dd84e935.json) at 2026-12-02T13:24:35.825Z lists the target as conjectural. The desk returned `not_open / set_aside` for assignment and reported three live reductions. This session held no lease. Checked 193 fork branches and the author's upstream PRs. No open PR. #7762 and #8170 are merged with accepted checker comments.

## Restricted branch

Keep case 35, exactly 19 guard-reading AND gates, ten ordinary AND gates, a suffix OR budget of 19, and the prefix through AND(3,15) and OR(12,42). In the sixth ordinary AND census, fix the third OR column to (wire 16 AND wire 32) OR wire 36. Permit the two other variable ORs to be independent or dependent. The inherited frontier has 43 independent and five dependent products, including four in both sets. There are 44 distinct products and 32 maximal ones. SHA-256 of the uncompressed frontier is 407d4c4b9366bf4ba4ca56cd30adea2e49a2a58029b271eb293ebb516b21e0ca.

Four workers grouped up to four maximal products, splitting unsuccessful groups in half. Discovery, integer replay and weighted fallback shared a 900-second wall limit. Sixteen certificates passed integer replay. At the strongest available floor, 35 distinct products cost at least 20 suffix ORs and nine cost at least 21. All 44 exceed the 19-OR budget. The weighted fallback had no residual products. A fresh census from the augmented rank archive also returned zero for this column. Relative to these records, 15 are individually forced and sufficient for exclusion; preserving every best available floor forces all 16.

## Lean separator lemma

Each block fixes two reads from one donor pool. These two fixed reads serve every product in the block, every input layout and every monotone circuit. An input port may read the anchor, the product, or any retained background truth column. The port list allows either distinguished read to occur arbitrarily many times in any order. If the original circuit separates all 52 positive and 468 negative rows, substituting both donor reads everywhere preserves the same output on all 520 rows. The port induction orders the input lists in the appropriate direction for each row. Induction over the gates propagates this order to the output. The file also checks that the block lists have 44 entries with no duplicates. A source decoder compares their union to the parent frontier and independently checks every signed read. The OR-cost certificates were replayed in Python. The theorem verifies the encoded table floors and separator transfer.

## Direct SAT experiment

The physical 63-gate prefix extends OR(12,42) by AND(16,32) at wire 45 and OR(36,45) at wire 46. This fixes the gate placement more tightly than the column census. CaDiCaL used operator bounds, the shared-guard budget, at least 19 guard reads, all positives and five specified negative seeds. Its 180-second budget ended **UNKNOWN**, with 59 encoded rows and zero decoded candidates. The unrestricted 63-gate existence question remains open.

## Verification and reproduction

Lean 4.36.0, checker checkout 8107bd7567fb95beace18a8200901e8054d78065. ACCEPTED (check): PEqualNP.Research.PlaneCase35Sixteen36MaskedSeparator; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2170 constants. Verified 95 manifest source hashes and compared definition sources with upstream 4c3b21f97d45f12abba3b95ed9acc8ec6359d70e. The single-file contribution is 9e9b3e50061df1042fe9448a39460b0803ba60fa, based on that upstream commit. The desk set the unit aside and already has three live reductions. This auxiliary lemma is available on the fork.

From the cumulative branch, use the repository's pinned Lean environment and the CaDiCaL binary from that toolchain.

```bash
timeout 900 bash -s <<'REPLAY'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-16-36-mask1-postmask-frontier-147.json.gz
h=407d4c4b9366bf4ba4ca56cd30adea2e49a2a58029b271eb293ebb516b21e0ca
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-16-36-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-148.jsonl.gz" --pair 16 36 --mask 1 >/tmp/disc148
python -u "$p" verify "$f" "$h" "$s-grouped-148.jsonl.gz" --pair 16 36 --mask 1 --output /tmp/left148.gz >/tmp/ver148
h=$(gzip -dc /tmp/left148.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left148.gz "$h" "$s-weighted-148.jsonl.gz" --pair 16 36 --mask 1 >/tmp/wgt148
python -u "$p" verify /tmp/left148.gz "$h" "$s-weighted-148.jsonl.gz" --pair 16 36 --mask 1 --output /tmp/last148.gz >/tmp/end148

REPLAY
OPENBLAS_NUM_THREADS=1 python research/order3_case35_signed_witness_table.py --checkpoint 148
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Sixteen36MaskedSeparator.lean research/statements/PlaneCase35Sixteen36MaskedSeparator.txt check
set -eu
r=research/results
s=$r/case35-h19-16-36-mask1
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-147.json.gz" "57c7182df2961ba0fdd0bcb9bbf924ef7e95cca35dd409961964b664ad1231de" 148 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --skip-empty --ledger "$s-grouped-148.jsonl.gz" >/tmp/all148


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 16 32 --after-fifteen OR 36 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit148.txt --solver "$CADICAL"
```

## Results and next frontier

```text
group size, passed: [((4, False), 6), ((4, True), 2)]
group size, passed: [((2, False), 2), ((2, True), 10)]
group size, passed: [((1, True), 4)]
floor histogram [(20, 11), (21, 5)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
private product positions (sorted frontier, one per record) [7, 14, 41, 10, 35, 1, 0, 37, 4, 5, 11, 12, 29, 8, 38, 3]
minimum fixed ledger/read choices 16
block size / multiplicity [(1, 3), (2, 4), (3, 5), (4, 2), (5, 2)]
independent / dependent / distinct 43 5 44
source records / selected records / product floors 16 16 [(20, 35), (21, 9)]
minimum records / individually forced 15 15 one-based selected [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16]
minimum records / individually forced 16 16 one-based selected [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(16,32) then OR(36,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-16-36-mask1-grouped-148.jsonl.gz [(20, 11), (21, 5)]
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
fresh (16, 36, 1) 2649 331883 0 0 0
ranks / sha256 12576 85a45150147d1d76e49fcd8389dae20bea5c33dbcfd523d5ad50238eb4c023eb
covered / residual / maximal 1661 924 829
mask / distinct / distinct missing / layouts missing 0 969 756 759
mask / distinct / distinct missing / layouts missing 1 897 194 210
mask / distinct / distinct missing / layouts missing 2 669 157 194
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (16, 42, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332741 58 463 47 468 216 65a6c3d814982162a4b59032f5dd2cb6a2842bd85cfeb2acdaaa667df7c3a72a
survivors with marginal but no common-pool coverage 0
```
