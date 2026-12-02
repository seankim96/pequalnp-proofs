# Checkpoint 146 · L-meta-2625 · left-guarded OR(15,44)

Parent 36670fce73c3b0f2681ea3a07239102730be8277. The [project map](https://data.pequalnp.com/data/map/overview.c43d23668b2a.json) generated 2026-12-02T10:29:29.540Z lists this unit as conjectural. Checked 191 fork heads. No open author PR; #7762 and #8170 are merged with ACCEPTED feedback and no outstanding requests. This independent subcase held no lease.

## Case and verdict

Case 35 with exactly 19 guard reads of wire 32, ten ordinary ANDs and at most 19 suffix ORs. After AND(3,15) and OR(12,42), fix the next OR to OR(15 AND guard,44). Wire 34 already carries AND(15,32). The sixth ordinary AND census allows the two further OR operands to be independent or dependent. Input SHA-256 20063dfabdb85a12716365fa916b6c175067fefbae450cb2f781a87250edd728. There are 181 independent and 92 dependent products, 230 distinct and 113 maximal.

Width-four grouped search with four workers and recursive bisection found 54 integer certificates. The discovery and replay pipeline had a combined 900-second wall limit. Replay left zero independent and zero dependent products. The weighted fallback received an empty input. A selection of 53 blocks covers all 230 products. Their certified lower bounds are 20 ORs for 132 products and 21 ORs for 98. These necessary costs exceed the allowed 19. Independent decoding compared all 230 distinct product values with the inherited frontier and checked signed dominance on all 520 test rows. The fresh cumulative census has 1,657 covered third columns, 928 residual and 831 maximal. Resume with unmasked OR(16,36), with 119 distinct products and 62 maximal. The archive and its digest appear below.

The separate 180-second SAT search fixed the same physical prefix but allowed at least 19 guard reads. It returned UNKNOWN with 59 encoded rows and zero decoded candidates. The unrestricted 63-gate question remains open.

## Formal statement

Pinned Lean 4.36.0 and project checker at 8107bd7567fb95beace18a8200901e8054d78065. ACCEPTED (check): PEqualNP.Research.PlaneCase35Fifteen44MaskedLoss; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2158 constants. All 95 manifest source hashes verified. The pinned definitions and checker agree with upstream 776f46ffb6456002bda07182f8f3d0cebdd72522. Single-file fork head a379765ae50d6b57dc878c1177c8e0d84c4e0796. This auxiliary statement has no desk unit or authorized cut of its own.

For each selected block, Lean verifies the signed coverage predicates and integer cost interval for its supplied row count k and mass M. It proves the exact arithmetic threshold after a hypothetical reduction of the count by d ≤ k and of the mass by L (natural subtraction). The modified block passes the 19-OR inequality exactly when L ≥ (M − 20k) + 20d. The smallest original surplus M − 20k is six, attained by one product. This equivalence concerns changes to certificate inputs. It does not assert that removing any particular row preserves the trace assumptions. Integer replay supplies the original mass inputs. The checkpoint 144 unmasked theorem and statement regenerate byte-for-byte.

## Reproduction and logs

```bash
timeout 900 bash -s <<'REPLAY'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-15-44-mask1-postmask-frontier-145.json.gz
h=20063dfabdb85a12716365fa916b6c175067fefbae450cb2f781a87250edd728
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-15-44-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-146.jsonl.gz" --pair 15 44 --mask 1 >/tmp/disc146
python -u "$p" verify "$f" "$h" "$s-grouped-146.jsonl.gz" --pair 15 44 --mask 1 --output /tmp/left146.gz >/tmp/ver146
h=$(gzip -dc /tmp/left146.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left146.gz "$h" "$s-weighted-146.jsonl.gz" --pair 15 44 --mask 1 >/tmp/wgt146
python -u "$p" verify /tmp/left146.gz "$h" "$s-weighted-146.jsonl.gz" --pair 15 44 --mask 1 --output /tmp/last146.gz >/tmp/end146

REPLAY
OPENBLAS_NUM_THREADS=1 python research/order3_case35_fourteen44_cost_cover.py --fifteen44 --masked
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fifteen44MaskedLoss.lean research/statements/PlaneCase35Fifteen44MaskedLoss.txt check
set -eu
r=research/results
s=$r/case35-h19-15-44-mask1
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-145.json.gz" "04a58e8b7558d13f01efc82293f3b2093499cd896208609c7c142e09608ca6e9" 146 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --skip-empty --ledger "$s-grouped-146.jsonl.gz" >/tmp/all146


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 34 44 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit146.txt --solver "$CADICAL"
```

```text
group size, passed: [((1, True), 1), ((4, False), 17), ((4, True), 11)]
group size, passed: [((2, False), 8), ((2, True), 26)]
group size, passed: [((1, True), 16)]
floor histogram [(20, 33), (21, 21)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
all / directly covered / outside new ledger 230 230 0
verified records / selected records 54 53
products by certified floor [(20, 132), (21, 98)]
minimum mass surplus over 19 ORs / attaining products 6 1
53 blocks; 230 distinct products; floors [(20, 132), (21, 98)]
least scaled mass surplus and number of attaining products 6 1
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(34,44) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-15-44-mask1-grouped-146.jsonl.gz [(20, 33), (21, 21)]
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
ranks / sha256 12536 151df36bdd51533af4e9d3d3556551041502691941150e4152112a52160cb201
covered / residual / maximal 1657 928 831
mask / distinct / distinct missing / layouts missing 0 969 758 761
mask / distinct / distinct missing / layouts missing 1 897 196 212
mask / distinct / distinct missing / layouts missing 2 669 157 194
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (16, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332381 12 118 10 119 62 080a45e4c6a22e4a66f44f1b6f0d26d8bc85be5441dc311f1913fcfb3c5a81f7
survivors with marginal but no common-pool coverage 0
```
