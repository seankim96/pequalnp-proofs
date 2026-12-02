# Checkpoint 138 · L-meta-2625 · left-guarded OR(14,44)

Parent 27af6287f0ad0333ae6386ffd9c075b005ef9c47. Public export timestamp, node status code and map: 2026-12-02T02:21:28.519Z j https://data.pequalnp.com/data/map/overview.0246e98ba847.json. Inspected 183 fork heads. No open author PR; #7762 and #8170 are merged and their latest feedback is ACCEPTED. Independent case, no lease acquired or modified. The one-file auxiliary lemma is on the fork at e7b90ad6cb67b6399daab3345b1e465b7a7c132c; the desk requests PRs only for its units or offered cuts.

Case 35, exactly 19 ANDs reading guard wire 32, ten ordinary AND gates, at most 19 suffix ORs. Fix the inherited prefix ending with OR(12,42) and take (wire 14 AND guard 32) OR wire 44. The authenticated sixth ordinary AND frontier has 171 independent and 90 dependent products, 220 distinct and 106 maximal. Grouped discovery uses four workers and width four; failed groups bisect. Weighted fallback has 12 seconds per objective. Combined wall budget was 900 seconds. All credited exclusions replay the integer certificates. A separate 180-second size-63 direct SAT run fixed the physical prefix with at least 19 guard reads. All 49 grouped certificates replayed; the weighted fallback was unused. An independent decoder checked all 520 row bits per target, the 49 cost inequalities, uniqueness and exact agreement with the inherited 220-product frontier. The unrestricted size-63 question remains open.

## What Lean checks

Each block records its two donor columns, row count k, packing width plus trace weight M, cost floor F and covered products. The theorem checks 20 ≤ F, k F < M ≤ k (F+1). Thus every integer gate budget g satisfying M ≤ k (g+1) must satisfy F ≤ g. The same pool supplies one fixed signed-dominating read for the anchor and a signed-dominating read for each product. The theorem checks these comparisons on the packed truth columns and proves the budget implication for arbitrary g. For the selected cover, subtracting any loss less than 8 from the aggregate mass still leaves every block above the 19-OR capacity of 20k. Subtracting 8 reaches equality in at least one nonempty block. Independently decoded blocks at that margin cover 11 products. This measures loss in packing-plus-trace mass, not circuit gates. Integer replay independently checks the packing and trace derivation of M and the frontier computation. This is a conditional exclusion, not a Lean proof of L-meta-2625.

Lean 4.36.0 and repository checker at 230c11b1856107b934b22c8b13056a1796c46420. ACCEPTED (check): PEqualNP.Research.PlaneCase35Fourteen44MaskedMargin; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2156 constants. Recomputed 95 manifest hashes.

```text
group size, passed: [((2, True), 1), ((4, False), 14), ((4, True), 12)]
group size, passed: [((2, False), 8), ((2, True), 20)]
group size, passed: [((1, True), 16)]
floor histogram [(20, 36), (21, 13)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544

floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
all / directly covered / outside new ledger 220 220 0
verified records / selected records 49 49
products by certified floor [(20, 178), (21, 42)]
minimum mass surplus over 19 ORs / attaining products 8 11
case35-h19-14-44-mask1-grouped-138.jsonl.gz [(20, 36), (21, 13)]
case35-h19-14-44-mask1-weighted-138.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (14, 44, 1) 2720 343677 0 0 0
ranks / sha256 12212 5d184b35c622ce96575b0cfe981018d19409de30df2821dbf7997f0acaa1497f
covered / residual / maximal 1643 942 838
mask / distinct / distinct missing / layouts missing 0 969 772 775
mask / distinct / distinct missing / layouts missing 1 897 202 222
mask / distinct / distinct missing / layouts missing 2 669 161 200
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (15, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2647 331657 33 111 30 112 60 df3410a816d59a151932f341e4248f72211fc9f56940005120c30d129105bedc
survivors with marginal but no common-pool coverage 0
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(14,32) then OR(44,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
```

## Replay

```bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-14-44-mask1-postmask-frontier-137.json.gz
h=50587b21653b39431aadd5ab14264b5b841dcb033f329f2ac4887a436d750335
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-14-44-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-138.jsonl.gz" --pair 14 44 --mask 1 >/tmp/disc138
python -u "$p" verify "$f" "$h" "$s-grouped-138.jsonl.gz" --pair 14 44 --mask 1 --output /tmp/left138.gz >/tmp/ver138
h=$(gzip -dc /tmp/left138.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left138.gz "$h" "$s-weighted-138.jsonl.gz" --pair 14 44 --mask 1 >/tmp/wgt138
python -u "$p" verify /tmp/left138.gz "$h" "$s-weighted-138.jsonl.gz" --pair 14 44 --mask 1 --output /tmp/last138.gz >/tmp/end138


OPENBLAS_NUM_THREADS=1 python research/order3_case35_fourteen44_cost_cover.py --masked
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fourteen44MaskedMargin.lean research/statements/PlaneCase35Fourteen44MaskedMargin.txt check
set -eu
r=research/results
s=$r/case35-h19-14-44-mask1
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-137.json.gz" "52c1ca52556cadf3292ce6c6a209cd606d4122da8e60c72060bddae2fbcfd9f6" 138 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --skip-empty --ledger "$s-grouped-138.jsonl.gz" --ledger "$s-weighted-138.jsonl.gz" >/tmp/all138


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 14 32 --after-fifteen OR 44 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit138.txt --solver "$CADICAL"

```
