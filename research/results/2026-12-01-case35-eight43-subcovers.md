# L-meta-2625 · checkpoint 121 · unguarded OR(8,43)

Fork parent bf300b2aaa70582475904267333aca7f96f9b4b3. The project map at 2026-12-01T09:24:35.694Z lists 2625 as a conjecture. No open PR by seankim96, 166 fork branch heads. #7762 and #8170 were merged with ACCEPTED checker comments. Desk paused new assignments and returned zero holdings. No lease issued, renewed or released. The subcover theorem is research for this conjecture with no corresponding desk unit or authorized cut. Its single-file fork commit is 24dde1f6253f42585fa8630d93b9fb9de7767aed.

## Integer exclusions and unrestricted search status

Fix case 35 and the exact SAT prefix below through unguarded OR(8,43). Assume exactly nineteen ANDs reading wire 32, ten ordinary ANDs, and at most nineteen suffix ORs. The inherited sixth-ordinary-AND frontier contains 155 independent and 49 dependent products with one in both, or 203 distinct products with 68 maximal representatives. Grouped discovery used four workers, groups of four, and bisection. Integer replay on 52 positive and 468 negative rows covered every product with 33 certificates. Seventeen have suffix OR floor 20 and sixteen have floor 21. There was no weighted fallback model to solve. A separate CaDiCaL run with at least nineteen guard reads had 180 seconds and reported UNKNOWN. No unrestricted 63-gate verdict follows.

## Exact characterization of certificate subcovers

Rows of the incidence matrix correspond to distinct frontier products in increasing integer order. Entries are one-based line numbers of grouped certificates whose verified donor pool supplies the product and the prior AND. We recomputed the entire matrix after discovery and compared it with the literals in both the Lean source and recorded statement. Every selection covering these rows must contain lines 1–32 because each has a product for which it is the only eligible line. Conversely those 32 lines hit every row. Thus there is exactly one minimum subcover, and line 33 is optional. This quantifies over arbitrary selections, and concerns the original 33 certificates. The matrix-to-circuit mapping uses the integer checker. Lean proves the subcover characterization for the explicit matrix.

The pinned Lean 4.36.0 checker used base 28164b458838a782a295f813b2160036f737cbe7. Its verifier source, driver, build settings, toolchain pin and definitions tree match observed upstream 9a6b1307719b95ab9d9bf75a252b2c6448ea1f83.

## Repacking the floor-20 pools

For all 17 original floor-20 pools, compute the maximum attainable packing width at each compatible row count using independent-set dynamic programming in the conflict components, then convolution. Try a witness at cardinality 129, the original row count, and the maximum row count, deduplicating sizes and stopping after the first strict improvement per pool. Each trial rebuilds the individual negative-row packings and runs the full circuit-floor checker with the original guard-off witness. Width by itself does not certify the new floor. The first batch of six pools prioritized the number of covered products without a floor-21 witness, with a 420-second wall budget. The remaining eleven had 600 seconds. A separate 240-second pass replayed every original and strengthened record and compared the strongest available certificate on each product. Five pools improved to floor 21 at cardinality 129. Their replayable certificates cover 58 additional products at floor 21, bringing that count from 62 to 120 of the 203. The remaining 83 have floor 20 in these ledgers. The sampled search gives no optimality claim for them.

We appended the strengthened ranks to the original certificates and reran the successor census. The final archive includes both. Parent counts were 1607 covered, 978 residual, 856 maximal. Previously certified empty cases remain covered when ranks are appended. The instructions below include a full historical replay. Next is OR(9,36), mask zero, with 222 distinct products and 95 maximal representatives.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35Eight43Subcovers; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2153 constants
PlaneCase35Eight43Subcovers 95 verified source hashes
group size, passed: [((4, False), 10), ((4, True), 7)]
group size, passed: [((2, False), 6), ((2, True), 14)]
group size, passed: [((1, True), 12)]
floor histogram [(20, 17), (21, 16)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 203 33 32
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(8,43) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
line / [rows, width, verified floor] / improved 2 [[129, 2196, 20], [132, 2240, 20]] False
line / [rows, width, verified floor] / improved 13 [[129, 2230, 21]] True
line / [rows, width, verified floor] / improved 1 [[129, 2122, 20], [151, 2448, 20]] False
line / [rows, width, verified floor] / improved 24 [[129, 2227, 21]] True
line / [rows, width, verified floor] / improved 27 [[129, 2229, 21]] True
line / [rows, width, verified floor] / improved 7 [[129, 2190, 20], [135, 2279, 20]] False
line / [rows, width, verified floor] / improved 3 [[129, 2156, 20], [137, 2273, 20]] False
line / [rows, width, verified floor] / improved 4 [[129, 2162, 20], [143, 2368, 20]] False
line / [rows, width, verified floor] / improved 5 [[129, 2161, 20], [138, 2288, 20]] False
line / [rows, width, verified floor] / improved 6 [[129, 2138, 20], [139, 2285, 20]] False
line / [rows, width, verified floor] / improved 8 [[129, 2219, 21]] True
line / [rows, width, verified floor] / improved 10 [[129, 2234, 20], [141, 2420, 20]] False
line / [rows, width, verified floor] / improved 14 [[129, 2209, 20], [133, 2267, 20]] False
line / [rows, width, verified floor] / improved 15 [[129, 2207, 21]] True
line / [rows, width, verified floor] / improved 16 [[129, 2196, 20], [138, 2329, 20]] False
line / [rows, width, verified floor] / improved 18 [[129, 2179, 20], [145, 2417, 20]] False
line / [rows, width, verified floor] / improved 21 [[129, 2213, 20], [138, 2350, 20], [139, 2364, 20]] False
verified original and improved records 33 5
original and new strongest recorded floors [(20, 141), (21, 62)] [(20, 83), (21, 120)]
products with a strictly stronger witness 58
source and statement agree on all 203 indexed donor lists
mandatory singleton-witness lines [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
case35-h19-8-43-mask0-grouped-121.jsonl.gz [(20, 17), (21, 16)]
case35-h19-8-43-mask0-weighted-121.jsonl.gz []
case35-h19-8-43-mask0-strengthened-121.jsonl.gz [(21, 3)]
case35-h19-8-43-mask0-strengthened-more-121.jsonl.gz [(21, 2)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (8, 43, 0) 2652 332713 0 0 0
ranks / sha256 11063 d79ae9a7a17f9092a8f737b50f896886384b0bc0a703e5e84bc83bfe356517ec
covered / residual / maximal 1609 976 855
mask / distinct / distinct missing / layouts missing 0 969 798 801
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (9, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2645 331300 90 208 48 222 95 7890c696f25510a4de1a64e465f98f61251fe9046324061cbe14448848f5c971
survivors with marginal but no common-pool coverage 0
```

## Reproduction

Set CADICAL to the pinned toolchain's executable. From the research checkout run the commands below. For the Lean check use the indicated checker base with the theorem and statement at their indicated paths.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 8 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit121.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-8-43-mask0-postmask-frontier-120.json.gz
h=173a9e94e717b4b541ddb18bf5eadd7b7ef15c685cd3b463fdc91cef08e4a168
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-8-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-121.jsonl.gz" --pair 8 43 --mask 0 >/tmp/disc121
python -u "$p" verify "$f" "$h" "$s-grouped-121.jsonl.gz" --pair 8 43 --mask 0 --output /tmp/left121.gz >/tmp/ver121
h=$(gzip -dc /tmp/left121.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left121.gz "$h" "$s-weighted-121.jsonl.gz" --pair 8 43 --mask 0 >/tmp/wgt121
python -u "$p" verify /tmp/left121.gz "$h" "$s-weighted-121.jsonl.gz" --pair 8 43 --mask 0 --output /tmp/last121.gz >/tmp/end121
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
s=research/results/case35-h19-8-43-mask0
timeout 180 python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-120.json.gz" 173a9e94e717b4b541ddb18bf5eadd7b7ef15c685cd3b463fdc91cef08e4a168 "$s-grouped-121.jsonl.gz" "$s-weighted-121.jsonl.gz" --case 8 43 0
timeout 420 python research/order3_case35_repack_grouped.py "$s-grouped-121.jsonl.gz" cd7c51f366fef91e3d0deb5235c212883a12a8ee538156e31a194daba772f13a "$s-strengthened-121.jsonl.gz" --lines 2 13 1 24 27 7
timeout 600 python research/order3_case35_repack_grouped.py "$s-grouped-121.jsonl.gz" cd7c51f366fef91e3d0deb5235c212883a12a8ee538156e31a194daba772f13a "$s-strengthened-more-121.jsonl.gz" --lines 3 4 5 6 8 10 14 15 16 18 21
timeout 240 python - <<'PYAUDIT'
import gzip,json
from pathlib import Path
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from order3_case35_grouped_prefix_frontier import frontier,verify
from order3_case35_h19_masked_point_pairs import supply_test

s=Path('research/results/case35-h19-8-43-mask0')
source=Path('lean/PEqualNP/Research/PlaneCase35Eight43Subcovers.lean').read_text()
statement=Path('research/statements/PlaneCase35Eight43Subcovers.txt').read_text()
dec=json.JSONDecoder()
def literal(text,key):
    return dec.raw_decode(text.split(key,1)[1].split(':=',1)[1].lstrip())[0]
groups=frontier(Path(str(s)+'-postmask-frontier-120.json.gz'),'173a9e94e717b4b541ddb18bf5eadd7b7ef15c685cd3b463fdc91cef08e4a168')
products=sorted(set.union(*groups))
def read(mode):
    return list(map(json.loads,gzip.open(str(s)+'-'+mode+'-121.jsonl.gz')))
original=read('grouped')+read('weighted')
strong=read('strengthened')+read('strengthened-more')
with ProcessPoolExecutor(max_workers=3) as workers:
    ranks=list(workers.map(verify,original+strong))
matrix=[]
guards=[supply_test([rank],43,8,0) for rank in ranks[:len(original)]]
for p in products:
    matrix.append([i for i,covers in enumerate(guards,1) if covers(p)])
for txt,key in [(source,'private def donors'),(statement,'let donors')]:
    assert literal(txt,key)==matrix
forced=sorted({r[0] for r in matrix if len(r)==1})
assert forced==list(range(1,33)) and all(set(r)&set(forced) for r in matrix)
best={rank[:2]:rank[2] for rank in ranks[:len(original)]}
def floors():
    return [max(best[ranks[i-1][:2]] for i in ids) for ids in matrix]
before=floors()
for rank in ranks[len(original):]:
    assert rank[:2] in best and best[rank[:2]]<rank[2]
    best[rank[:2]]=rank[2]
after=floors()
assert all(x<=y for x,y in zip(before,after))
print('verified original and improved records',len(original),len(strong))
print('original and new strongest recorded floors',sorted(Counter(before).items()),sorted(Counter(after).items()))
print('products with a strictly stronger witness',sum(x<y for x,y in zip(before,after)))
print('source and statement agree on all 203 indexed donor lists')
print('mandatory singleton-witness lines',forced)
PYAUDIT
set -eu
r=research/results
s=$r/case35-h19-8-43-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-120.json.gz" "b1db8da54cf217c9deee4bdffec92b471d96579ccc3c7bdebf5d25a9a28b78df" 121 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --skip-empty --ledger "$s-grouped-121.jsonl.gz" --ledger "$s-weighted-121.jsonl.gz" --ledger "$s-strengthened-121.jsonl.gz" --ledger "$s-strengthened-more-121.jsonl.gz" >/tmp/aug121
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Eight43Subcovers.lean research/statements/PlaneCase35Eight43Subcovers.txt check
```

SHA-256 values of decompressed archives

```text
cd7c51f366fef91e3d0deb5235c212883a12a8ee538156e31a194daba772f13a  case35-h19-8-43-mask0-grouped-121.jsonl.gz
c863d339fbab7bf1f1defb755900af321fc3d1eb9fabe884d45672e8ca859fda  case35-h19-8-43-mask0-strengthened-121.jsonl.gz
5075180901acb1bb3d2898bb6927991280b1c84157f86e16aeeb247ac10fe9bd  case35-h19-8-43-mask0-strengthened-more-121.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-8-43-mask0-weighted-121.jsonl.gz
7890c696f25510a4de1a64e465f98f61251fe9046324061cbe14448848f5c971  case35-h19-9-36-mask0-postmask-frontier-121.json.gz
d79ae9a7a17f9092a8f737b50f896886384b0bc0a703e5e84bc83bfe356517ec  case35-h19-postmask-ranks-121.json.gz
```
