# Checkpoint 128 · L-meta-2625 · OR(13,42), mask 0

Parent research commit bd80f53c2dbaac92880cacbf20c27d1feaecfdb9. The project export generated at 2026-12-01T16:27:27.879Z lists L-meta-2625 as a conjecture. Reviewed 173 fork branch heads and existing submissions. PRs #7762 and #8170 have merged with ACCEPTED feedback. No author PR was open. This auxiliary statement has no separate desk lease or offered cut. No lease was acquired, renewed or released. The one-file research branch is at 2bc54e8e3e1295be6d199f5095d41f0c21e69075. The posted unit remains open.

## Exact subcase

Fix the case-35 prefix below, third OR(13,42) with neither input masked, exactly 19 AND gates reading wire 32, ten ordinary AND gates and a suffix budget of 19 OR gates. The parent enumeration for the sixth ordinary AND supplies 277 independent and 32 dependent products, all distinct, with 88 maximal products. Its uncompressed SHA-256 is 30c6e2f84c95b34c43e22423fc3749a670cbf7d02e0ddbc7bea943962187ae80. All 309 products have an integer-replayed suffix OR floor of at least 20. This rules out this subcase under the inherited normal form. The larger SAT search allowing at least 19 guard reads returned UNKNOWN with zero decoded candidates.

## Budgets and checks

Grouped integer certificate discovery used four workers, groups of up to four maximal products and bisection, with a combined 600-second wall limit for discovery, replay and weighted fallback. The first pass already covered all 309 products with 39 verified certificates. No residual required a weighted witness. A separate three-worker strengthening run sought floor 21 with seed zero, group width four and its own 600-second wall limit. CaDiCaL had 180 seconds for the fixed-prefix SAT probe. The exact command below records the positive and negative seed rows and wiring constraints.

For each block of products the Lean theorem exhibits two fixed reads from the same certified preload pool. One read dominates the anchor product; the other simultaneously dominates every product in the block across all 520 signed rows. Any binary predicate closed under the two dominance relations can therefore be transported from this one pair to every anchor/product pair in that block. This step allows a continuation proof to establish its predicate just once per block. The generator retains the strongest verified floor available for each product and minimizes the number of (source record, fixed read) choices among those ledgers. The selected 67 blocks cover all 309 products, and the largest block covers 32. An independently reconstructed packing identifies 67 products with pairwise disjoint admissible strongest-floor record/read choices. Together these give matching lower and upper bounds of 67 for this ledger menu. If only floor 20 is required, 35 records suffice with product-specific reads. After targeted strengthening, 193 products improved from floor 20 to 21; 29 already had floor 21 and 87 retain floor 20. Independent bit-by-bit decoding checks both fixed reads and equality to the parent frontier. Integer OR costs, coverage of the inherited circuit normal form and menu optimality are checked outside the Lean theorem. In Lean, floors are attached numeric labels.

Pinned Lean 4.36.0, repository checker, local verdict ACCEPTED (check): PEqualNP.Research.PlaneCase35Thirteen42UniformReads. The checker, toolchain pin, manifest and project definitions matched between local base 28164b458838a782a295f813b2160036f737cbe7 and observed upstream dc0225ba64a6a90b94433dec3cac6789b0e199c9. Both older generator modes reproduced their committed Lean sources and expected statements byte-for-byte. The rank archive and next frontier include the targeted strengthening pass. Next is OR(13,43), mask 0, with 270 distinct products and 119 maximal representatives.

```text
group size, passed: [((4, False), 15), ((4, True), 7)]
group size, passed: [((2, False), 2), ((2, True), 28)]
group size, passed: [((1, True), 4)]
floor histogram [(20, 34), (21, 5)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
initial products / groups 280 20
group outcomes / uncovered [((3, False), 1), ((4, False), 19)] 280
group outcomes / uncovered [((1, False), 1), ((2, False), 36), ((2, True), 3)] 262
group outcomes / uncovered [((1, False), 34), ((1, True), 38)] 87
minimum fixed ledger/read choices 67
block size / multiplicity [(1, 17), (2, 16), (3, 8), (4, 4), (5, 3), (6, 4), (7, 2), (8, 2), (9, 2), (10, 4), (13, 2), (15, 1), (20, 1), (32, 1)]
independent / dependent / distinct 277 32 309
source records / selected records / product floors 80 67 [(20, 87), (21, 222)]
baseline / total / product floor transitions 39 80 [((20, 20), 87), ((20, 21), 193), ((21, 21), 29)]
strongest per product minimum witnesses 67 [2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 16, 17, 18, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 34, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]
floor 20 minimum witnesses 35 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38]
independent packing lower bound and zero-based product offsets 67 [0, 4, 6, 7, 8, 9, 10, 15, 16, 17, 19, 20, 23, 24, 26, 27, 28, 38, 40, 43, 52, 70, 71, 73, 134, 142, 146, 147, 148, 150, 151, 153, 154, 155, 156, 157, 159, 160, 161, 162, 163, 165, 170, 172, 173, 175, 176, 190, 191, 205, 206, 207, 210, 215, 240, 252, 254, 262, 268, 271, 274, 282, 284, 287, 295, 298, 301]
PlaneCase35Thirteen42UniformReads 95 verified source hashes
case35-h19-13-42-mask0-grouped-128.jsonl.gz [(20, 34), (21, 5)]
case35-h19-13-42-mask0-weighted-128.jsonl.gz []
case35-h19-13-42-mask0-target21-seed0-128.jsonl.gz [(21, 41)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (13, 42, 0) 2650 332250 0 0 0
ranks / sha256 11584 169d7cb7859568d3e25d1aa6010aaae4fcaaf3d0b932fb5993339d0d08fa41fc
covered / residual / maximal 1623 962 848
mask / distinct / distinct missing / layouts missing 0 969 784 787
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (13, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332221 56 254 22 270 119 3071fa568f3593a925121c7d20425f27b7c6305cdc7571eb378dbf3d0e8a2bd7
survivors with marginal but no common-pool coverage 0
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(13,42) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
```

## Reproduction

From the root of the research branch. The full census command replays all historical cases. This session used its incremental equivalent after authenticating the predecessor rank digest, checking the previous aggregate of 1621 covered, 964 residual and 849 maximal columns, and verifying the predecessor's selected next column.

```bash
timeout 600 bash <<'GROUPED'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-13-42-mask0-postmask-frontier-127.json.gz
h=30c6e2f84c95b34c43e22423fc3749a670cbf7d02e0ddbc7bea943962187ae80
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-13-42-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-128.jsonl.gz" --pair 13 42 --mask 0 >/tmp/disc128
python -u "$p" verify "$f" "$h" "$s-grouped-128.jsonl.gz" --pair 13 42 --mask 0 --output /tmp/left128.gz >/tmp/ver128
h=$(gzip -dc /tmp/left128.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left128.gz "$h" "$s-weighted-128.jsonl.gz" --pair 13 42 --mask 0 >/tmp/wgt128
python -u "$p" verify /tmp/left128.gz "$h" "$s-weighted-128.jsonl.gz" --pair 13 42 --mask 0 --output /tmp/last128.gz >/tmp/end128
GROUPED
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
s=research/results/case35-h19-13-42-mask0
f=$s-postmask-frontier-127.json.gz
h=30c6e2f84c95b34c43e22423fc3749a670cbf7d02e0ddbc7bea943962187ae80
prior=("$s-grouped-128.jsonl.gz" "$s-weighted-128.jsonl.gz")
for seed in 0; do
  out="$s-target21-seed$seed-128.jsonl.gz"
  timeout 600 python -u research/order3_case35_targeted_frontier.py "$f" "$h" "$out" "${prior[@]}" --case 13 42 0 --target 21 --seed "$seed" >/tmp/target128-"$seed"
  prior+=("$out")
done
python research/order3_case35_signed_witness_table.py --checkpoint 128
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Thirteen42UniformReads.lean research/statements/PlaneCase35Thirteen42UniformReads.txt check
set -eu
r=research/results
s=$r/case35-h19-13-42-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-127.json.gz" "f9aca222fa629d9cdeb4802b693644d60d9e74983a1c351d68fd6395c8ba6aeb" 128 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --skip-empty --ledger "$s-grouped-128.jsonl.gz" --ledger "$s-weighted-128.jsonl.gz" --ledger "$s-target21-seed0-128.jsonl.gz" >/tmp/all128
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 13 42 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit128.txt --solver "$CADICAL"
```

Independent menu audit (from the research root with PYTHONPATH=research). A feasible packing supplies a lower bound because any selected read can cover at most one of its listed products.

```python
from collections import Counter
from pathlib import Path
import gzip,json
from order3_case35_h19_zero_twelve_certificates import BASE,POS
from order3_case35_masked_certificate_cover import minimum_cover
from order3_case35_grouped_prefix_frontier import frontier,verify
s='research/results/case35-h19-13-42-mask0-'
l,r=frontier(Path(s+'postmask-frontier-127.json.gz'),'30c6e2f84c95b34c43e22423fc3749a670cbf7d02e0ddbc7bea943962187ae80')
records=[]
def hits(w,t):
    return (t & POS & w) == (t & POS) and (w>>52) == ((w&t)>>52)
for mode in ('grouped','weighted','target21-seed0'):
    for line in gzip.open(s+mode+'-128.jsonl.gz'):
        a,b,k=verify(json.loads(line))
        wires=(a,b,a&BASE[32],b&BASE[32])
        assert any(hits(w,BASE[3]&BASE[15]) for w in wires)
        records.append((k,{p for p in l|r if any(hits(w,p) for w in wires)}))
    if mode=='weighted': baseline=len(records)
hist=Counter()
best=[];threshold=[]
for p in sorted(l|r):
    old=max(k for k,hit in records[:baseline] if p in hit)
    new=max(k for k,hit in records if p in hit)
    hist[old,new]+=1
    best.append(frozenset(i for i,(k,hit) in enumerate(records,1) if k==new and p in hit))
    threshold.append(frozenset(i for i,(k,hit) in enumerate(records,1) if k>=20 and p in hit))
print('baseline / total / product floor transitions',baseline,len(records),sorted(hist.items()))
for label,clauses in [('strongest per product',best),('floor 20',threshold)]:
    selected=minimum_cover(clauses)
    assert all(c.intersection(selected) for c in clauses)
    print(label,'minimum witnesses',len(selected),selected)
# A family of products with pairwise disjoint allowed record/read choices
# certifies a lower bound independently of minimum_cover.
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csr_matrix
import numpy as np
products=sorted(l|r)
ranks=[verify(json.loads(line))
       for mode in ('grouped','weighted','target21-seed0')
       for line in gzip.open(s+mode+'-128.jsonl.gz')]
keys={p:set() for p in products}
for i,(a,b,k) in enumerate(ranks):
    reads=(a,a&BASE[32],b,b&BASE[32])
    if not any(hits(x,BASE[3]&BASE[15]) for x in reads):continue
    for j,y in enumerate(reads):
        for offset,p in enumerate(products):
            if i+1 in best[offset] and hits(y,p):
                keys[p].add(4*i+j)
unique={}
for index,p in enumerate(products):
    key=frozenset(keys[p])
    assert key
    unique.setdefault(key,index)
cols=sorted(unique, key=lambda a:(len(a), sorted(a)))
rows=[];columns=[]
for j,c in enumerate(cols):
    for i in c:
        rows.append(i);columns.append(j)
matrix=csr_matrix((np.ones(len(rows)),(rows,columns)), shape=(4*len(ranks),len(cols)))
res=milp(-np.ones(len(cols)),integrality=np.ones(len(cols)),bounds=Bounds(0,1),
         constraints=LinearConstraint(matrix,-np.inf,1),options={'time_limit':12})
if res.x is not None:
    witness=[cols[j] for j,n in enumerate(res.x) if n>0.5]
    assert len(set().union(*witness))==sum(map(len,witness))
    print('independent packing lower bound and zero-based product offsets',len(witness),
          sorted(unique[c] for c in witness))
```

Uncompressed SHA-256

```text
774d90d88215c3ae0b4d7affd9af9c21f985bff6f2fca1b0972c4d7919419eac  case35-h19-13-42-mask0-grouped-128.jsonl.gz
4a350e4a7b1533d57333bb369085b608acf1a051facfe3a7db84706d2deab17e  case35-h19-13-42-mask0-target21-seed0-128.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-13-42-mask0-weighted-128.jsonl.gz
3071fa568f3593a925121c7d20425f27b7c6305cdc7571eb378dbf3d0e8a2bd7  case35-h19-13-43-mask0-postmask-frontier-128.json.gz
169d7cb7859568d3e25d1aa6010aaae4fcaaf3d0b932fb5993339d0d08fa41fc  case35-h19-postmask-ranks-128.json.gz
```
