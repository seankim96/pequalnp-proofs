# Checkpoint 134 · L-meta-2625 · masked third OR(14,42)

Starting fork commit 39a4a8f79b017a3e411d51f92f1a59aa0dca95d5. Public export 2026-12-01T22:26:07.699Z lists the unit as conjecture. Inspected 179 fork branches and open upstream PRs by seankim96. None open. #7762 and #8170 have accepted checks and are merged, with no outstanding requests. No desk lease acquired, renewed or released for this independent case. Desk accepts proofs of its units and authorized cuts. One-file auxiliary fork commit 8a12fb46414045c6991d075a082c64b4d9bf5263.

## Scope and search budget

Case 35 with the inherited prefix, wire 32 read by exactly nineteen AND gates, ten ordinary ANDs, at most nineteen suffix ORs. The third OR computes (wire 14 AND wire 32) OR wire 42. The sixth ordinary AND frontier initially had 77 independent products and five dependent products (all five shared), including 53 maximal products. Grouped discovery and integer replay used four workers, maximum group size four, bisection and a 900-second wall budget including weighted fallback. The weighted optimizer has a 12-second limit per objective. The independent CEGIS probe used CaDiCaL for up to 180 seconds on the physical prefix with AND(14,32) at wire 45 and OR(42,45) at wire 46. It allows at least 19 guard reads. A timeout means UNKNOWN.

## Signed witness substitution under monotone Boolean continuations

For each product, keep only records attaining its strongest replayed suffix-OR floor. Form a finite covering problem on (record, read) choices: a fixed read may be either donor wire, directly or through the guard. Require that the same record also supplies the fixed anchor. Select a minimum cover for this catalog by exact search. Independently, each of the 25 records has a private product for which no other record attains its best floor, even with per-product read selection. Thus 25 is also a lower bound; the 25 fixed choices attain it. Private product indices appear below. Assign each product to one selected choice and recheck the integers encoded in the Lean source against the independently authenticated parent frontier, bit by bit across all 520 input rows.

Lean proves that for each block there are two fixed reads x,y from its one donor pair. Every product in the block, on every row index and under every coordinatewise monotone two-input Boolean function f, satisfies the signed comparison: on positive rows f(anchor,product) ≤ f(x,y), and on negative rows f(x,y) ≤ f(anchor,product). In particular both reads can be fixed before choosing the product, row or continuation. Fixing all other input bits in a monotone circuit on a row gives such a function. The table proves the transfer property. Integer replay establishes each record's cost and the census checks branch coverage; the minimum-cover calculation is outside Lean. No unrestricted 63-gate lower bound follows.

The pinned compiler reports deprecated proof rewrite names if_true and if_false. They resolve on Lean 4.36.0. Pinned Lean 4.36.0. Compared repository checker, verifier, toolchain and definition paths at local base 28164b458838a782a295f813b2160036f737cbe7 with upstream 9a0644a14036d3ed451d30b4140ee8ac42681e4f. ACCEPTED (check): PEqualNP.Research.PlaneCase35Fourteen42MaskedWitnesses; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 2157 constants.

```text
group size, passed: [((1, True), 1), ((4, False), 10), ((4, True), 3)]
group size, passed: [((2, False), 1), ((2, True), 19)]
group size, passed: [((1, True), 2)]
floor histogram [(20, 17), (21, 8)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544

floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
private product positions (sorted frontier, one per record) [3, 8, 4, 9, 55, 17, 68, 23, 71, 13, 14, 10, 19, 0, 21, 26, 27, 29, 30, 32, 33, 35, 5, 6, 1]
minimum fixed ledger/read choices 25
block size / multiplicity [(1, 3), (2, 10), (3, 5), (4, 3), (5, 1), (6, 1), (7, 1), (9, 1)]
independent / dependent / distinct 77 5 77
source records / selected records / product floors 25 25 [(20, 51), (21, 26)]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(14,32) then OR(42,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-14-42-mask1-grouped-134.jsonl.gz [(20, 17), (21, 8)]
case35-h19-14-42-mask1-weighted-134.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (14, 42, 1) 2651 332339 0 0 0
ranks / sha256 11944 44ed5a0c725a644e4e90ce5606c3381c152e33939010a62339aa749a29bb16b2
covered / residual / maximal 1635 950 842
mask / distinct / distinct missing / layouts missing 0 969 776 779
mask / distinct / distinct missing / layouts missing 1 897 205 225
mask / distinct / distinct missing / layouts missing 2 669 162 201
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (14, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332713 28 150 28 150 65 cadc1ee2002f9741a575db0f6ea6a0612e7b3b578265b7320b84b9b8d19b0ea9
survivors with marginal but no common-pool coverage 0
PlaneCase35Fourteen42MaskedWitnesses 95 verified source hashes
```

## Reproduction

The incremental census authenticated the previous archive, checked its aggregate counts and confirmed the selected successor. The full census command below also rechecks the historical cases.

```bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-14-42-mask1-postmask-frontier-133.json.gz
h=81391152a1465b6e3b8c57ad18ec7a15627ff25236ede20217e3b3481eecaf4b
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-14-42-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-134.jsonl.gz" --pair 14 42 --mask 1 >/tmp/disc134
python -u "$p" verify "$f" "$h" "$s-grouped-134.jsonl.gz" --pair 14 42 --mask 1 --output /tmp/left134.gz >/tmp/ver134
h=$(gzip -dc /tmp/left134.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left134.gz "$h" "$s-weighted-134.jsonl.gz" --pair 14 42 --mask 1 >/tmp/wgt134
python -u "$p" verify /tmp/left134.gz "$h" "$s-weighted-134.jsonl.gz" --pair 14 42 --mask 1 --output /tmp/last134.gz >/tmp/end134
OPENBLAS_NUM_THREADS=1 python research/order3_case35_signed_witness_table.py --checkpoint 134
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fourteen42MaskedWitnesses.lean research/statements/PlaneCase35Fourteen42MaskedWitnesses.txt check
set -eu
r=research/results
s=$r/case35-h19-14-42-mask1
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-133.json.gz" "5bdf9d4ec90bae93c76f6f4747fbd92fa4777270d746936bf6ec10079bcb1dd5" 134 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --skip-empty --ledger "$s-grouped-134.jsonl.gz" --ledger "$s-weighted-134.jsonl.gz" >/tmp/all134
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 14 32 --after-fifteen OR 42 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit134.txt --solver "$CADICAL"
```

Uncompressed SHA-256

```text
d47b52ed4785f6b42b4fdce21f81988939892eff643d80b5eb8adcbf4c43d4ce  case35-h19-14-42-mask1-grouped-134.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-14-42-mask1-weighted-134.jsonl.gz
cadc1ee2002f9741a575db0f6ea6a0612e7b3b578265b7320b84b9b8d19b0ea9  case35-h19-14-43-mask0-postmask-frontier-134.json.gz
44ed5a0c725a644e4e90ce5606c3381c152e33939010a62339aa749a29bb16b2  case35-h19-postmask-ranks-134.json.gz
```
