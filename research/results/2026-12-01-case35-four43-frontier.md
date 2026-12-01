# L-meta-2625 · checkpoint 115 · OR(4,43)

The unrestricted 63-gate problem is open. The fork began at 6f5845f88eb7950f1213520557baa1623625fb55. The project export read 2026-12-01T03:21:36.057Z [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]. The desk reported a pause and zero held units for seankim96. There was no lease to renew or release. Checked 160 fork heads and no open upstream PRs by this author. Both #7762 and #8170 are merged with checker exit 0 and no actionable changes. Upstream checker base a7dd5ce6e9106840085f965eea7a24ed15c44801.

## Conditional circuit exclusion

Fix case 35 through OR(39,40), AND(7,41), AND(3,15), OR(12,42) and then OR(4,43), with mask zero. Assume exactly 19 ANDs reading guard wire 32, ten ordinary ANDs and at most 19 suffix ORs. Starting archive digest 4565c5d65b60eff9628757ec1eae6411775237573dd8890c56ca7e346cc562f8 contains 156 independent and 35 dependent sixth-AND products, 191 distinct and 67 maximal. Four workers grouped up to four maximal representatives at a time and bisected failures. Integer certificate replay verified all 52 positive and 468 negative tests. All 191 products are excluded: 24 certificates yield a suffix-OR floor of 20 and nine yield 21. The weighted MILP fallback had zero residual products and solved no models. The minimum subcover and full cumulative conditional census appear below.

Two direct searches with the pinned CaDiCaL kept the physical prefix and allowed at least 19 guard reads. The first used a 180-second budget. The second used 120 seconds and added the 140 packing rows of one-based grouped entry 22. Both returned UNKNOWN with zero decoded circuits. These timeouts give no impossibility result.

## A certificate for upper bounds on packing width

A compatible set of k negative rows can use at most one row in each class of a proper coloring of the compatibility graph. Let the weight of a row be its maximum flag-packing width against its false sources, and cap(c) be the largest such weight in color c. For any threshold t, k times t plus the sum over all colors of max(cap(c)−t,0) bounds the total selected width from above. The new standalone Lean theorem proves the exact slack in this upper bound for arbitrary natural caps and an injective selection of colors. There are three nonnegative contributions: the difference between each occupied cap and its actual width, the shortfall below t at each occupied cap, and the excess above t from unoccupied colors. The theorem assumes the injection and the individual width caps. Construction of the graph, clique and coloring, including the optional vertex splits below, is separately replayed by integer code.

We generated width lower witnesses by the existing componentwise exact cardinality dynamic program. For an upper certificate, use thresholds taken from differences of successive optimum widths, decompose the conflict graph into components, and partition positive-excess rows into incompatible classes. In a component we choose a heaviest remaining vertex and try maximal classes containing it. A row incompatible for packing with every member can move into the class of a heaviest remaining row without increasing the weight of either class. Checked class membership, coverage and pair tests suffice to replay any recorded partition without solving the partition problem.

Where the single partition is loose we optionally branch on a recorded row in its conflict component. If omitted it is removed. If taken, its excess is charged and all incompatible candidates are removed. Leaves use the inherited color classes, recomputing maxima after restriction. Component upper bounds add, since distinct conflict components have no cross conflicts. Replay checks both branches and takes the larger bound. The archives contain explicit clique lower witnesses, class partitions and split trees; generation used finite enumeration with no node cutoff. Bounds are for the packing subproblem and do not assert existence of a circuit.

We tested all k from 97 to the computed clique capacity in each of the three exceptional pools of checkpoint 114 and current grouped entry 22. Across the four pools the unsplit partitions match the attained widths for 57 of 136 size/pool pairs. Fourteen internal take/omit nodes across the saved thresholds close the remaining gaps: the replay matches all 136 upper and lower witnesses exactly. The output gives the per-pool counts and largest gap before and after splitting. On entry 22 the original circuit-floor checker also replayed width-optimized witnesses at each k=129…140. A 129-row, width-2220 witness still forces 21 suffix ORs on eight products of this frontier, versus 140 rows in the original certificate.

Pinned Lean 4.36.0 and the repository checker verified PlanePackingColorWidthSlack. Its statement and one-file fork commit 87468fe965d1465fb317f90e9a17499bba7b598a are preserved. The desk posted no matching standard unit and issued no cut lease. No new upstream PR.

```text
ACCEPTED (check): PEqualNP.Research.PlanePackingColorWidthSlack; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2149 constants
PlanePackingColorWidthSlack 95 verified source hashes
group size, passed: [((3, False), 1), ((4, False), 10), ((4, True), 6)]
group size, passed: [((1, True), 1), ((2, False), 5), ((2, True), 16)]
group size, passed: [((1, True), 10)]
floor histogram [(20, 24), (21, 9)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 191 33 32
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(4,43) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(4,43) with at least 19 ANDs reading wire 32: UNKNOWN, 196 encoded rows, 0 decoded candidates
pool / sizes / tight / largest gap ['0x200', '0x100032000'] 30 22 1 after splits 30 0
pool / sizes / tight / largest gap ['0x200', '0x100030040'] 29 0 2 after splits 29 0
pool / sizes / tight / largest gap ['0x200', '0x32040'] 33 26 1 after splits 33 0
pool / sizes / tight / largest gap ['0x200', '0x6802900d00900029000000001000000320500004c01000000400000001400000000000000000000000400000010580000000000000000000000000000110000240'] 44 9 2 after splits 44 0
checked sizes / floors [(129, 21, 2220), (130, 21, 2236), (131, 21, 2252), (132, 21, 2267), (133, 21, 2282), (134, 21, 2297), (135, 21, 2312), (136, 21, 2327), (137, 21, 2342), (138, 21, 2357), (139, 21, 2372), (140, 21, 2386)]
strongest observed / k / width 21 129 2220
covered distinct products 8
fresh (4, 43, 0) 2652 332713 0 0 0
ranks / sha256 10808 b4086b4182c563b65d86eaac828100674c0c4be591c1e59ccea0ce77caa6b1e7
covered / residual / maximal 1597 988 861
mask / distinct / distinct missing / layouts missing 0 969 810 813
mask / distinct / distinct missing / layouts missing 1 897 212 232
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (5, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332381 82 269 35 288 120 ef9ff24864512655651f33e08a92ae73aee4d2b10eb30d5885040c8afeace2f4
survivors with marginal but no common-pool coverage 0
```

Resume from the next column and digest above. Digests refer to decompressed JSON/JSONL bytes.

```text
cdc1730bc7e2094e9abf1cfaef29eae24787d4e3cecab8ed01b21c9ea0b62fd9  case35-h19-4-36-mask0-threshold-colors-115.json.gz
889dedabaf6462b39fd606f8b0d17077e8abd9d00e25392ee5311ea8fa0bd1e8  case35-h19-4-43-mask0-grouped-115.jsonl.gz
d516d6b92ce1832f05477809e76d97cf89aee77e614b2e5c9ecd9d8c7bd3317a  case35-h19-4-43-mask0-record22-threshold-colors-115.json.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-4-43-mask0-weighted-115.jsonl.gz
ef9ff24864512655651f33e08a92ae73aee4d2b10eb30d5885040c8afeace2f4  case35-h19-5-36-mask0-postmask-frontier-115.json.gz
b4086b4182c563b65d86eaac828100674c0c4be591c1e59ccea0ce77caa6b1e7  case35-h19-postmask-ranks-115.json.gz
```

## Reproduction

Use the fork research checkout with CADICAL set to the pinned binary, and the recorded upstream base and statement for the Lean checker.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 4 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit115.txt --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 4 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --negative-seed 19 --negative-seed 20 --negative-seed 21 --negative-seed 25 --negative-seed 33 --negative-seed 161 --negative-seed 176 --negative-seed 196 --negative-seed 262 --negative-seed 350 --negative-seed 360 --negative-seed 363 --negative-seed 366 --negative-seed 367 --negative-seed 370 --negative-seed 375 --negative-seed 463 --negative-seed 46 --negative-seed 198 --negative-seed 48 --negative-seed 377 --negative-seed 63 --negative-seed 135 --negative-seed 192 --negative-seed 200 --negative-seed 379 --negative-seed 260 --negative-seed 280 --negative-seed 296 --negative-seed 321 --negative-seed 325 --negative-seed 329 --negative-seed 330 --negative-seed 263 --negative-seed 407 --negative-seed 427 --negative-seed 446 --negative-seed 1 --negative-seed 3 --negative-seed 4 --negative-seed 7 --negative-seed 15 --negative-seed 142 --negative-seed 143 --negative-seed 402 --negative-seed 190 --negative-seed 232 --negative-seed 241 --negative-seed 243 --negative-seed 245 --negative-seed 250 --negative-seed 289 --negative-seed 285 --negative-seed 303 --negative-seed 344 --negative-seed 352 --negative-seed 381 --negative-seed 445 --negative-seed 347 --negative-seed 451 --negative-seed 2 --negative-seed 173 --negative-seed 40 --negative-seed 62 --negative-seed 106 --negative-seed 104 --negative-seed 213 --negative-seed 64 --negative-seed 42 --negative-seed 83 --negative-seed 102 --negative-seed 127 --negative-seed 156 --negative-seed 166 --negative-seed 193 --negative-seed 5 --negative-seed 268 --negative-seed 171 --negative-seed 278 --negative-seed 328 --negative-seed 348 --negative-seed 410 --negative-seed 12 --negative-seed 13 --negative-seed 44 --negative-seed 55 --negative-seed 39 --negative-seed 49 --negative-seed 99 --negative-seed 119 --negative-seed 305 --negative-seed 118 --negative-seed 121 --negative-seed 116 --negative-seed 123 --negative-seed 138 --negative-seed 140 --negative-seed 146 --negative-seed 398 --negative-seed 197 --negative-seed 277 --negative-seed 251 --negative-seed 254 --negative-seed 24 --negative-seed 274 --negative-seed 392 --negative-seed 74 --negative-seed 418 --negative-seed 436 --negative-seed 141 --negative-seed 153 --negative-seed 159 --negative-seed 234 --negative-seed 311 --negative-seed 158 --negative-seed 11 --negative-seed 76 --negative-seed 75 --negative-seed 86 --negative-seed 9 --negative-seed 217 --negative-seed 68 --negative-seed 270 --negative-seed 257 --negative-seed 282 --negative-seed 442 --negative-seed 333 --negative-seed 272 --negative-seed 458 --negative-seed 281 --negative-seed 73 --negative-seed 47 --negative-seed 185 --negative-seed 51 --negative-seed 103 --negative-seed 88 --negative-seed 107 --negative-seed 298 --negative-seed 112 --negative-seed 226 --seconds 120 --witness /tmp/circuit115b.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-4-43-mask0-postmask-frontier-114.json.gz
h=4565c5d65b60eff9628757ec1eae6411775237573dd8890c56ca7e346cc562f8
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-4-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-115.jsonl.gz" --pair 4 43 --mask 0 >/tmp/disc115
python -u "$p" verify "$f" "$h" "$s-grouped-115.jsonl.gz" --pair 4 43 --mask 0 --output /tmp/left115.gz >/tmp/ver115
h=$(gzip -dc /tmp/left115.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left115.gz "$h" "$s-weighted-115.jsonl.gz" --pair 4 43 --mask 0 >/tmp/wgt115
python -u "$p" verify /tmp/left115.gz "$h" "$s-weighted-115.jsonl.gz" --pair 4 43 --mask 0 --output /tmp/last115.gz >/tmp/end115
if grep -q 'union, maximal 0 0 0 0' /tmp/end115; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-114.json.gz" "aec2a2244eac3137e56dee97053e80477e116cf9843ccb25575f39c7a2833580" 115 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --skip-empty --ledger "$s-grouped-115.jsonl.gz" --ledger "$s-weighted-115.jsonl.gz" >/tmp/all115
fi
python research/order3_case35_masked_certificate_cover.py "$f" 4565c5d65b60eff9628757ec1eae6411775237573dd8890c56ca7e346cc562f8 "$s-grouped-115.jsonl.gz" "$s-weighted-115.jsonl.gz" --case 4 43 0
export OPENBLAS_NUM_THREADS=1
a=research/results/case35-h19-4-36-mask0
b=research/results/case35-h19-4-43-mask0
gzip -dc "$b-grouped-115.jsonl.gz" | sed -n '22p' | gzip -c >/tmp/ledger115-current.gz
python research/order3_case35_threshold_colors.py "$a-weighted-114.jsonl.gz" "$a-threshold-colors-115.json.gz" --replay
python research/order3_case35_threshold_colors.py /tmp/ledger115-current.gz "$b-record22-threshold-colors-115.json.gz" --replay
PYTHONPATH=research python - <<'PYROWS'
from pathlib import Path
import gzip,json
from order3_case35_packing_capacity import BASE,POS,packing,prune_sources,check_record
from order3_case35_h19_masked_point_pairs import supply_test
from order3_case35_grouped_prefix_frontier import frontier
p=Path('research/results')
r=list(map(json.loads,gzip.open(next(p.glob('*grouped-115.jsonl.gz')),'rt')))[21]
d=json.load(gzip.open(next(p.glob('*record22-threshold-colors-115.json.gz')),'rt'))[0]
assert r[:2]==d['preloads']
a,b=(int(s,16) for s in r[:2])
q=prune_sources([*BASE,a,b])
packs=[packing(tuple(sorted({v & POS for v in q if not v>>(52+j)&1 and (v&POS).bit_count()>1}))) for j in range(468)]
# Recompute all existing port tests for each changed row set.
from concurrent.futures import ProcessPoolExecutor
def test(item):
 k,rows=item
 cert=dict(r[2],packs=[[j,packs[j]] for j in rows])
 try: floor=check_record((a,b,cert,None))[-1]
 except ValueError as e: return (k,None,str(e))
 return (k,floor,sum(len(packs[j]) for j in rows))
with ProcessPoolExecutor(max_workers=3) as exe:
 ranks=list(exe.map(test,[(k,rs) for k,rs in d['cliques'] if k>=129]))
print('checked sizes / floors',ranks)
best=max((floor,-k,width) for k,floor,width in ranks if floor is not None)
print('strongest observed / k / width',best[0],-best[1],best[2])
elig=supply_test([(a,b,best[0])],43,4,0)
left,right=frontier(next(p.glob('*4-43-mask0-postmask-frontier-114.json.gz')),'4565c5d65b60eff9628757ec1eae6411775237573dd8890c56ca7e346cc562f8')
print('covered distinct products',sum(map(elig,left|right)))
PYROWS
node tools/check-lean.mjs lean/PEqualNP/Research/PlanePackingColorWidthSlack.lean research/statements/PlanePackingColorWidthSlack.txt check
```
