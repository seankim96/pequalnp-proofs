# Checkpoint 139 · L-meta-2625 · OR(15,36)

Parent 0631470c0fe83d8a5f48c58971fd27c7da0d7b77. Public export timestamp, node status code and map: 2026-12-02T03:28:06.247Z j https://data.pequalnp.com/data/map/overview.178f666e4e97.json. Inspected 184 fork heads. No open author PR; #7762 and #8170 are merged and their latest feedback is ACCEPTED. Independent case, no lease acquired or modified. The one-file auxiliary lemma is on the fork at 906894fc0d97812fcc59361c85575d445899b3ea; the desk requests PRs only for its units or offered cuts.

Case 35, exactly 19 ANDs reading guard wire 32, ten ordinary AND gates, at most 19 suffix ORs. Fix the inherited prefix ending with OR(12,42) and take unmasked OR(15,36). The authenticated sixth ordinary AND frontier has 111 independent and 30 dependent products, 112 distinct and 60 maximal. Grouped discovery uses four workers and width four; failed groups bisect. Weighted fallback has 12 seconds per objective. Combined wall budget was 900 seconds. All credited exclusions replay the integer certificates. A separate 180-second size-63 direct SAT run fixed the physical prefix with at least 19 guard reads. The 23 grouped witnesses covered all 112 products. The weighted fallback was unused. Integer replay gives OR floors 20 for 92 products and 21 for 20. The generator decodes the Lean data, checks 520 rows per target, rejects duplicate products and requires set equality with the inherited frontier. The unrestricted size-63 question remains open.

## What Lean checks

The theorem certifies a fixed pair of donor reads for each of the 23 blocks. Replace the anchor and one product by that pair in a bank of Boolean inputs. There may be any common prefix, intervening inputs, and suffix. For any project Monotone2 circuit, at every intermediate or output wire the original value is at most the substituted value on positive rows; the inequality reverses on negative rows. The same donor pair works for every product of its block and for every row, circuit, and wire. The proof uses the project evaluator and covers fan-out. Lean checks signed dominance and the recorded floor labels. The integer replay supplies the cost argument and the census. This does not settle the unrestricted lower bound.

Lean 4.36.0 and repository checker at 8107bd7567fb95beace18a8200901e8054d78065. ACCEPTED (check): PEqualNP.Research.PlaneCase35Fifteen36CircuitContext; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2169 constants. Recomputed 95 manifest hashes.

```text
group size, passed: [((4, False), 7), ((4, True), 8)]
group size, passed: [((2, False), 1), ((2, True), 13)]
group size, passed: [((1, True), 2)]
floor histogram [(20, 17), (21, 6)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544

floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
minimum fixed ledger/read choices 23
block size / multiplicity [(1, 1), (2, 7), (3, 1), (4, 2), (5, 3), (6, 5), (7, 2), (12, 1), (15, 1)]
independent / dependent / distinct 111 30 112
source records / selected records / product floors 23 23 [(20, 92), (21, 20)]
case35-h19-15-36-mask0-grouped-139.jsonl.gz [(20, 17), (21, 6)]
case35-h19-15-36-mask0-weighted-139.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (15, 36, 0) 2647 331657 0 0 0
ranks / sha256 12235 14612ff4879a24c1fe42824363785a53d0ed80504d7c9c8a79ceee4efb72e741
covered / residual / maximal 1645 940 837
mask / distinct / distinct missing / layouts missing 0 969 770 773
mask / distinct / distinct missing / layouts missing 1 897 202 222
mask / distinct / distinct missing / layouts missing 2 669 161 200
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (15, 36, 1) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2648 331646 5 50 3 51 36 1722407ecc2bff26437534aedc2a6f14a9f128a03a24a175ec5c077a017c13f9
survivors with marginal but no common-pool coverage 0
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(15,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
```

## Replay

```bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-15-36-mask0-postmask-frontier-138.json.gz
h=df3410a816d59a151932f341e4248f72211fc9f56940005120c30d129105bedc
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-15-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-139.jsonl.gz" --pair 15 36 --mask 0 >/tmp/disc139
python -u "$p" verify "$f" "$h" "$s-grouped-139.jsonl.gz" --pair 15 36 --mask 0 --output /tmp/left139.gz >/tmp/ver139
h=$(gzip -dc /tmp/left139.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left139.gz "$h" "$s-weighted-139.jsonl.gz" --pair 15 36 --mask 0 >/tmp/wgt139
python -u "$p" verify /tmp/left139.gz "$h" "$s-weighted-139.jsonl.gz" --pair 15 36 --mask 0 --output /tmp/last139.gz >/tmp/end139


OPENBLAS_NUM_THREADS=1 python research/order3_case35_signed_witness_table.py --checkpoint 139
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fifteen36CircuitContext.lean research/statements/PlaneCase35Fifteen36CircuitContext.txt check
set -eu
r=research/results
s=$r/case35-h19-15-36-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-138.json.gz" "5d184b35c622ce96575b0cfe981018d19409de30df2821dbf7997f0acaa1497f" 139 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --skip-empty --ledger "$s-grouped-139.jsonl.gz" --ledger "$s-weighted-139.jsonl.gz" >/tmp/all139


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 15 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit139.txt --solver "$CADICAL"

```
