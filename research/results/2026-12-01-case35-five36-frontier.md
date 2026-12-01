# L-meta-2625 · checkpoint 116 · OR(5,36)

## Conditional exclusion of a third OR

Case 35 fixes the physical prefix shown in the SAT commands below, ending in OR(12,42), OR(5,36). Mask zero leaves both operands of this third OR unguarded. In the conditional counting argument there are exactly 19 ANDs that read guard wire 32, ten ordinary ANDs, and at most 19 suffix OR gates. The sixth-ordinary-AND frontier inherited from checkpoint 115 has 269 independent and 35 dependent products with 16 in common, or 288 distinct products and 120 maximal representatives. Its decompressed SHA-256 is ef9ff24864512655651f33e08a92ae73aee4d2b10eb30d5885040c8afeace2f4.

Group discovery began with quartets of maximal representatives and bisected failed groups. Of 76 replayed grouped certificates, 25 require at least 20 suffix ORs and 51 require at least 21. They exclude 278 distinct products, leaving ten dependent products with three maximal representatives. Three further weighted certificates each require at least 20 ORs. The final replay leaves zero products. The integer checker reconstructs the packing tests on the 52 positive and 468 negative projective-plane rows and checks coverage against the authenticated starting frontier. This is a finite certificate-backed exclusion under the stated prefix and gate budgets. No unrestricted 63-gate conclusion follows.

The discovery MILPs used a single thread and a 12-second limit per optimization, with up to four independent workers. Status 2 refers to infeasibility of the row-selection MILP at the stated row count. Status 0 denotes optimal termination of that model. The circuit-floor verifier replays the returned integer witnesses. The two separate direct CaDiCaL experiments used at least 19 guard reads, all positive rows, and the negative seeds in the commands below. The second adds the 144 row indices of grouped entry 38. The budgets were 180 and 120 seconds. Both results were UNKNOWN. Neither run decoded a candidate.

## Weighted clique certificates

PlanePackingCliqueSplit proves a necessary and sufficient condition for a universal weighted clique bound over a finite live set containing a pivot. The first premise bounds every clique after erasing the pivot. The second charges its weight and bounds every remaining clique on the pivot's mutual neighbors. The theorem handles natural weights, zero weights, empty cliques and a directed Boolean edge table. It formally justifies the vertex split step of the packing certificates, while numeric coverage, coloring and row tests are verified separately. Repository-pinned Lean 4.36.0 compiled the source. The first checker attempt returned FAULT (verifier exit 137, no verdict). A fresh attempt set LEAN_NUM_THREADS=1 and MALLOC_ARENA_MAX=2. The repository checker ran in check mode against the archived research statement at upstream base 28164b458838a782a295f813b2160036f737cbe7. One-file fork commit d6134df032e25f03db142ec48662414d4ea0fbc8.

The first pool for the width experiment is grouped entry 38. The next three are the weighted ledger in order. Tested sizes in this order: 97–144 (48 sizes), 97–128 (32 sizes), 97–123 (27 sizes), 97–128 (32 sizes). Each recorded clique supplies an attainable total width. Each checked color partition with threshold t and checked split trees supplies an upper bound. The per-pool counts below compare upper and attainable values. For each archived tree the pruning search either retains the pivot with recursively pruned children or replaces the whole subtree by its inherited coloring. A cost/bound dynamic program combines the independent conflict components. A second dynamic program covers the listed sizes with thresholds attaining the original split envelope. Among these archived choices the output minimizes retained internal nodes, then retained partitions. Independent replay checks each resulting certificate on the regenerated compatibility graph. All 35 archived split nodes and all 12 thresholds across the four pools were necessary within this pruning search. The regenerated certificate objects matched the originals, so only one archive is retained. These bounds are tight for all 139 cardinality/pool pairs. This optimization concerns witness width for a fixed packing pool. The subtree cost/bound dynamic program also matched exhaustive subtree selection on 100 small deterministic synthetic forests.

Finally the circuit-floor verifier reused the optimized row witnesses with the original guard and exceptional-port evidence. We tested cardinality 129 on the grouped pool. On each exceptional pool we selected the smallest cardinality attaining its strongest computed short-mode floor in 97–128, then checked that witness against the circuit rule. The figures below count unique members of this frontier covered by each pool independently, so overlapping counts need not add.

## Project and resumption

Fork parent 239add41ec8aa7db5b426d4419f0491d939eb954. Project map observation: 2026-12-01T04:27:26.918Z [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]. The desk paused assignments and reported holding zero. No lease was issued or released. The account had zero open upstream PRs and its fork had 161 prepared heads at the start. PRs #7762 and #8170 are merged, with checker exit 0 and no pending review action. The project requires a posted unit or an authorized cut for a new upstream PR. The new auxiliary result is on its own one-file fork branch research/l-meta-2625-clique-split. Unrestricted L-meta-2625 remains conjectural. Continue at the next column and digest from the census below. The first full historical census rerun was interrupted (process exit 137). The resumed census authenticated the parent ranks, matched the 51 earlier case IDs in the parent journal, reconstructed its 1597 covered, 988 residual and 861 maximal columns, and verified its next-column choice. It inherited those earlier zero residues because the new ranks only add eligible donors, then recomputed the current column and successor. The reproduction command below includes a full rerun of all historical columns.

```text
ACCEPTED (check): PEqualNP.Research.PlanePackingCliqueSplit; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2149 constants
PlanePackingCliqueSplit 95 verified source hashes
group size, passed: [((4, False), 25), ((4, True), 5)]
group size, passed: [((2, False), 24), ((2, True), 26)]
group size, passed: [((1, False), 3), ((1, True), 45)]
floor histogram [(20, 25), (21, 51)]
independent, dependent, union, maximal 0 10 10 3 a69cfb9083c0429e8644dcc68d649cf6038c909bcd94409a18343d8ac7caec4e
0x1000250000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2)] floor 20
0x1000050400 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0x250400 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2)] floor 20
floor histogram [(20, 3)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 288 79 76
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(5,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(5,36) with at least 19 ANDs reading wire 32: UNKNOWN, 200 encoded rows, 0 decoded candidates
pool / sizes / tight / largest gap pool 1 48 18 1 after splits 48 0
pool / sizes / tight / largest gap pool 2 32 0 4 after splits 32 0
pool / sizes / tight / largest gap pool 3 27 0 1 after splits 27 0
pool / sizes / tight / largest gap pool 4 32 4 1 after splits 32 0
sizes / original nodes, thresholds / optimal nodes, thresholds / retained thresholds 48 (2, 3) (2, 3) [15, 16, 17]
sizes / original nodes, thresholds / optimal nodes, thresholds / retained thresholds 32 (28, 3) (28, 3) [14, 15, 16]
sizes / original nodes, thresholds / optimal nodes, thresholds / retained thresholds 27 (2, 2) (2, 2) [15, 16]
sizes / original nodes, thresholds / optimal nodes, thresholds / retained thresholds 32 (3, 4) (3, 4) [14, 15, 16, 17]
pool / sizes / tight / largest gap pool 1 48 18 1 after splits 48 0
pool / sizes / tight / largest gap pool 2 32 0 4 after splits 32 0
pool / sizes / tight / largest gap pool 3 27 0 1 after splits 27 0
pool / sizes / tight / largest gap pool 4 32 4 1 after splits 32 0
pool / old rows / tested rows / width / floor / covered products 1 144 129 2236 21 6
pool / old rows / tested rows / width / floor / covered products 2 127 97 1698 20 6
pool / old rows / tested rows / width / floor / covered products 3 123 97 1693 20 6
pool / old rows / tested rows / width / floor / covered products 4 128 97 1702 20 4
fresh (5, 36, 0) 2650 332381 0 0 0
ranks / sha256 10887 66c6428c1f02086c0f98c744d322df91ca0a97d97d96840255c61ac19a3647b5
covered / residual / maximal 1599 986 860
mask / distinct / distinct missing / layouts missing 0 969 808 811
mask / distinct / distinct missing / layouts missing 1 897 212 232
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (5, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332713 107 195 30 223 91 db95213bf88f680dae183dc83b20aeff3e82c95abcf2d9aa7adbb7ba75c1ff88
survivors with marginal but no common-pool coverage 0
```

## Reproduction

In the fork research checkout, set CADICAL to the binary from the pinned toolchain. The checker command uses the one-file checkout with cached project dependencies and a copy of the statement from this research branch. The budget for the width discovery process was 450 seconds across four pools; the search has no internal node cap. Replay does not invoke the optimizer.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 5 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit116.txt --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 5 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --negative-seed 16 --negative-seed 20 --negative-seed 21 --negative-seed 25 --negative-seed 33 --negative-seed 59 --negative-seed 176 --negative-seed 187 --negative-seed 196 --negative-seed 262 --negative-seed 321 --negative-seed 350 --negative-seed 363 --negative-seed 367 --negative-seed 463 --negative-seed 34 --negative-seed 46 --negative-seed 198 --negative-seed 48 --negative-seed 62 --negative-seed 63 --negative-seed 192 --negative-seed 200 --negative-seed 379 --negative-seed 218 --negative-seed 213 --negative-seed 263 --negative-seed 275 --negative-seed 280 --negative-seed 296 --negative-seed 314 --negative-seed 329 --negative-seed 375 --negative-seed 402 --negative-seed 407 --negative-seed 413 --negative-seed 142 --negative-seed 143 --negative-seed 427 --negative-seed 432 --negative-seed 446 --negative-seed 1 --negative-seed 4 --negative-seed 7 --negative-seed 9 --negative-seed 15 --negative-seed 49 --negative-seed 101 --negative-seed 167 --negative-seed 188 --negative-seed 195 --negative-seed 243 --negative-seed 245 --negative-seed 273 --negative-seed 320 --negative-seed 352 --negative-seed 370 --negative-seed 360 --negative-seed 17 --negative-seed 371 --negative-seed 419 --negative-seed 441 --negative-seed 3 --negative-seed 55 --negative-seed 44 --negative-seed 67 --negative-seed 60 --negative-seed 64 --negative-seed 68 --negative-seed 51 --negative-seed 102 --negative-seed 135 --negative-seed 123 --negative-seed 148 --negative-seed 162 --negative-seed 163 --negative-seed 164 --negative-seed 239 --negative-seed 415 --negative-seed 158 --negative-seed 178 --negative-seed 193 --negative-seed 5 --negative-seed 204 --negative-seed 41 --negative-seed 181 --negative-seed 268 --negative-seed 272 --negative-seed 333 --negative-seed 454 --negative-seed 278 --negative-seed 328 --negative-seed 294 --negative-seed 311 --negative-seed 344 --negative-seed 351 --negative-seed 410 --negative-seed 140 --negative-seed 146 --negative-seed 138 --negative-seed 436 --negative-seed 141 --negative-seed 42 --negative-seed 53 --negative-seed 348 --negative-seed 88 --negative-seed 99 --negative-seed 98 --negative-seed 221 --negative-seed 103 --negative-seed 153 --negative-seed 159 --negative-seed 197 --negative-seed 234 --negative-seed 251 --negative-seed 254 --negative-seed 24 --negative-seed 261 --negative-seed 260 --negative-seed 445 --negative-seed 274 --negative-seed 282 --negative-seed 76 --negative-seed 75 --negative-seed 78 --negative-seed 79 --negative-seed 126 --negative-seed 233 --negative-seed 232 --negative-seed 303 --negative-seed 113 --negative-seed 270 --negative-seed 257 --negative-seed 322 --negative-seed 2 --negative-seed 458 --negative-seed 83 --negative-seed 111 --negative-seed 73 --negative-seed 281 --negative-seed 74 --negative-seed 298 --negative-seed 112 --negative-seed 226 --seconds 120 --witness /tmp/circuit116b.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-5-36-mask0-postmask-frontier-115.json.gz
h=ef9ff24864512655651f33e08a92ae73aee4d2b10eb30d5885040c8afeace2f4
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-5-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-116.jsonl.gz" --pair 5 36 --mask 0 >/tmp/disc116
python -u "$p" verify "$f" "$h" "$s-grouped-116.jsonl.gz" --pair 5 36 --mask 0 --output /tmp/left116.gz >/tmp/ver116
h=$(gzip -dc /tmp/left116.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left116.gz "$h" "$s-weighted-116.jsonl.gz" --pair 5 36 --mask 0 >/tmp/wgt116
python -u "$p" verify /tmp/left116.gz "$h" "$s-weighted-116.jsonl.gz" --pair 5 36 --mask 0 --output /tmp/last116.gz >/tmp/end116
if grep -q 'union, maximal 0 0 0 0' /tmp/end116; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-115.json.gz" "b4086b4182c563b65d86eaac828100674c0c4be591c1e59ccea0ce77caa6b1e7" 116 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --skip-empty --ledger "$s-grouped-116.jsonl.gz" --ledger "$s-weighted-116.jsonl.gz" >/tmp/all116
fi
python research/order3_case35_masked_certificate_cover.py "$f" ef9ff24864512655651f33e08a92ae73aee4d2b10eb30d5885040c8afeace2f4 "$s-grouped-116.jsonl.gz" "$s-weighted-116.jsonl.gz" --case 5 36 0
python - <<'PYROWS'
import gzip,json
from pathlib import Path
root=Path('research/results')
weighted=list(map(json.loads,gzip.open(next(root.glob('*weighted-116.jsonl.gz')),'rt')))
grouped=list(map(json.loads,gzip.open(next(root.glob('*grouped-116.jsonl.gz')),'rt')))
r=38
# Use all exceptional pools, and the simple certificate used by direct SAT.
with gzip.open('/tmp/pools116.jsonl.gz','wt') as f:
 for row in [grouped[r-1],*weighted]:print(json.dumps(row,separators=(',',':')),file=f)
print(r,len(weighted))

PYROWS
s=research/results/case35-h19-5-36-mask0
export OPENBLAS_NUM_THREADS=1
python research/order3_case35_threshold_colors.py /tmp/pools116.jsonl.gz "$s-threshold-colors-116.json.gz" --replay
python research/order3_case35_prune_split_certificates.py "$s-threshold-colors-116.json.gz" /tmp/pruned116.gz
python research/order3_case35_threshold_colors.py /tmp/pools116.jsonl.gz /tmp/pruned116.gz --replay
PYTHONPATH=research python - <<'PYFLOORS'
from pathlib import Path
import gzip
import json
from concurrent.futures import ProcessPoolExecutor
from order3_case35_packing_capacity import BASE, POS, packing, prune_sources, check_record, repeated_weight, min_or_weight
from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_masked_point_pairs import supply_test

root = Path('research/results')
prefix = 'case35-h19-5-36-mask0'
profiles = json.load(gzip.open(root/f'{prefix}-threshold-colors-116.json.gz'))
with gzip.open('/tmp/pools116.jsonl.gz','rt') as stream:
    records = list(map(json.loads,stream))
ind,dep = frontier(root/f'{prefix}-postmask-frontier-115.json.gz',
                   'ef9ff24864512655651f33e08a92ae73aee4d2b10eb30d5885040c8afeace2f4')

def audit(arg):
    d,r = arg
    assert d['preloads'] == r[:2]
    a,b = map(lambda h: int(h,16),r[:2])
    pool = prune_sources([*BASE,a,b])
    packs = [packing(tuple(sorted({s & POS for s in pool if not s>>(52+j)&1 and (s&POS).bit_count()>1}))) for j in range(468)]
    if r[3] is None:
        k,rows = next((k,rows) for k,rows in d['cliques'] if k==129)
    else:
        assert r[3][2] == 4
        def score(kr):
            k,rows = kr
            trace = 2*min(repeated_weight(k),min_or_weight(k,2))
            width = sum(len(packs[j]) for j in rows)
            return ((width+trace+k-1)//k-1,-k)
        options = [(k,rows) for k,rows in d['cliques'] if 97<=k<=128]
        k,rows = max(options,key=score)
    cert = dict(r[2],packs=[(j,packs[j]) for j in rows])
    rank = check_record((a,b,cert,r[3]))
    supplies = supply_test([rank],36,5,0)
    return len(r[2]['packs']), k, sum(len(packs[j]) for j in rows),rank[-1],sum(map(supplies,ind|dep))
with ProcessPoolExecutor(max_workers=3) as workers:
    for i,result in enumerate(workers.map(audit,zip(profiles,records,strict=True)),1):
        print('pool / old rows / tested rows / width / floor / covered products',i,*result,flush=True)

PYFLOORS
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 node tools/check-lean.mjs lean/PEqualNP/Research/PlanePackingCliqueSplit.lean research/statements/PlanePackingCliqueSplit.txt check
```

SHA-256 values are for decompressed JSON and JSONL bytes.

```text
4c09599c089e864162fa912e08ade3b387bfdb6cacebdcb364076b27e5a7bece  case35-h19-5-36-mask0-grouped-116.jsonl.gz
4b553487c58094fd673b2c58bf6baf5d9d0bb81369ed8f841f2674d3522478af  case35-h19-5-36-mask0-threshold-colors-116.json.gz
109f7931f059a2ac513f284f3d6028f904f71e4384a8f8ef0f136fdd591591b0  case35-h19-5-36-mask0-weighted-116.jsonl.gz
db95213bf88f680dae183dc83b20aeff3e82c95abcf2d9aa7adbb7ba75c1ff88  case35-h19-5-43-mask0-postmask-frontier-116.json.gz
66c6428c1f02086c0f98c744d322df91ca0a97d97d96840255c61ac19a3647b5  case35-h19-postmask-ranks-116.json.gz
```
