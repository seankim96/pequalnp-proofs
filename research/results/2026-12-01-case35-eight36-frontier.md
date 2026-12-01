# L-meta-2625 · checkpoint 120 · unguarded OR(8,36)

Research parent 81dabe4a62f7a3b016344374db221d05d1d02f25. The project map snapshot generated 2026-12-01T08:20:33.569Z still lists 2625 as a conjecture. The desk paused new assignments and reported zero holdings for seankim96. No lease was issued, renewed or released. The fork had 165 branch heads and the account had no open upstream PR. Both #7762 and #8170 were merged with ACCEPTED comments and no outstanding change request. The project only takes PRs for posted units or authorized reductions. The new standalone lemma is preserved as a one-file fork commit 2af9a1079ec15427b03a40e148511e228dc942ff.

## Conditional sixth-AND exclusion

Use case 35 and the precise gate prefix below, ending in unguarded OR(8,36), with exactly nineteen ANDs reading wire 32, ten ordinary ANDs, and at most nineteen suffix ORs. The parent frontier has 176 independent and 62 dependent products, with eight in common. The 230 distinct products have 104 maximal representatives. The four-worker grouped search tries quartets of maximal products and bisects failed groups. Integer verification on 52 positive and 468 negative rows checks each certificate and its actual covered products. Among 43 certificates, 26 have suffix OR floor 20 and 17 have floor 21. Joint coverage eliminates the full frontier. Exact minimum subcover search found 40 sufficient and necessary within this ledger. As an independently checkable lower-bound witness, the archive lists 40 distinct products whose eligible sets of certificates are pairwise disjoint and nonempty. Each requires its own certificate. The weighted fallback ran zero models. A separate wider CaDiCaL run allowed at least nineteen guard reads and timed out after 180 seconds with UNKNOWN. Unrestricted 63-gate feasibility remains open.

With 43 new verified ranks appended to the authenticated parent archive, previously cleared columns remain covered. We checked parent totals 1605/980/857, recomputed the OR(8,36) census, then counted 1607 covered, 978 residual and 856 maximal distinct third columns. The next column is OR(8,43), mask zero, with 203 surviving products and 68 maximal. The full historical replay command appears below.

## Preserving the chosen exterior rows

PlanePackingBoundaryReplacement lifts local row substitutions to a whole packing graph with arbitrary cross-compatibility. Partition the rows into a replaceable interior A and a fixed exterior E. For each compatible interior selection X and exterior selection Y that can coexist, assume there is a compatible replacement in the retained interior K that still fits Y and matches X in size and total weight. The theorem constructs a global replacement preserving size, total weight and precisely the original selected exterior vertices. Directed relations and zero weights are allowed. The Lean 4.36.0 repository checker used base 28164b458838a782a295f813b2160036f737cbe7. The checker driver, verifier source, toolchain pin, build configuration and definitions tree matched observed upstream 1b4b58137fe55d3371cd330452c1cbf3badbd993.

In each original conflict component, mark up to two rows of highest conflict degree as exterior, breaking ties by row ID. For every compatible subset of these exterior rows, restrict the interior to their common neighbors and compute all attainable (size,width) pairs by exact bitset DP. Accept an interior-row deletion only if every conditional spectrum stays equal. Check the final induced table again and verify that every retained interior row is individually necessary in its component. Components form complete joins, so combining their conditional spectra preserves every actual exterior selection. The joint trace counts are computed as products. Global minimality of the kernel is open.

We used one grouped certificate per floor, choosing the shortest original packing. Each discovery and replay had a 480-second wall budget. Replaying compares all boundary row IDs, retained IDs and complete conditional spectra. A separate check (300 seconds) compared all triples (exact exterior subset, size, weight) with brute force on 120 small graphs. It also tested the earlier interior-only deletion criterion after removing boundary rows from its input, and found conditional pairs it loses on the real graphs. A final 240-second check reconstructed replacement witnesses for the two actual circuit certificates, preserving their chosen boundary rows and width, then measured the new floors with the integer checker. The exact replacements give 20 on both lines. On line 40 the original certificate gives 21: preserving all three packing quantities still allows the circuit checker to give a weaker bound because source probes depend on the selected rows. The 43 original certificates used in the census are unmodified. A further 180-second check maximizes attainable width with the same cardinality and the same fixed exterior rows on line 40. The numerical circuit exclusions and the Lean theorem have separate verdicts.

```text
ACCEPTED (check): PEqualNP.Research.PlanePackingBoundaryReplacement; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2149 constants
PlanePackingBoundaryReplacement 95 verified source hashes
group size, passed: [((4, False), 13), ((4, True), 13)]
group size, passed: [((2, False), 4), ((2, True), 22)]
group size, passed: [((1, True), 8)]
floor histogram [(20, 26), (21, 17)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 230 43 40
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43]
pairwise disjoint nonempty donor sets 40
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(8,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
ledger line / floor 2 20
input / fixed boundary / retained interior / deleted / distinct joint traces 468 98 225 145 1792720717930698493280256
ledger line / floor 40 21
input / fixed boundary / retained interior / deleted / distinct joint traces 468 108 242 118 435631134457159733867102208
120 small graphs verified by brute force, including exact retained boundary labels
line / components losing a conditional pair under interior-only reduction / first lost (trace,size,width) 2 7 ((8,), 1, 17)
line / components losing a conditional pair under interior-only reduction / first lost (trace,size,width) 40 10 ((252,), 1, 17)
original and substituted floor 20 20
line / rows / fixed chosen boundary / substituted rows / total width / floor / covered products 2 130 40 47 2124 20 9
original and substituted floor 21 20
line / rows / fixed chosen boundary / substituted rows / total width / floor / covered products 40 141 40 45 2341 20 6
Maximum-width replacement on line 40:
original and substituted floor 21 21
line / rows / fixed chosen boundary / substituted rows / total width / floor / covered products 40 141 40 38 2390 21 6
case35-h19-8-36-mask0-grouped-120.jsonl.gz [(20, 26), (21, 17)]
case35-h19-8-36-mask0-weighted-120.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (8, 36, 0) 2650 332381 0 0 0
ranks / sha256 11025 b1db8da54cf217c9deee4bdffec92b471d96579ccc3c7bdebf5d25a9a28b78df
covered / residual / maximal 1607 978 856
mask / distinct / distinct missing / layouts missing 0 969 800 803
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (8, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332713 151 155 49 203 68 173a9e94e717b4b541ddb18bf5eadd7b7ef15c685cd3b463fdc91cef08e4a168
survivors with marginal but no common-pool coverage 0
```

## Reproduction

Set CADICAL to the executable in the pinned Lean distribution and run in the research checkout. Use the recorded checker base with the proof and statement at the indicated paths for the Lean command.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 8 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit120.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-8-36-mask0-postmask-frontier-119.json.gz
h=d470d1a2727d4e02121c2f2ea3fc2f56fc60f778bb07f75c4e652cf74543f932
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-8-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-120.jsonl.gz" --pair 8 36 --mask 0 >/tmp/disc120
python -u "$p" verify "$f" "$h" "$s-grouped-120.jsonl.gz" --pair 8 36 --mask 0 --output /tmp/left120.gz >/tmp/ver120
h=$(gzip -dc /tmp/left120.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left120.gz "$h" "$s-weighted-120.jsonl.gz" --pair 8 36 --mask 0 >/tmp/wgt120
python -u "$p" verify /tmp/left120.gz "$h" "$s-weighted-120.jsonl.gz" --pair 8 36 --mask 0 --output /tmp/last120.gz >/tmp/end120
set -eu
r=research/results
s=$r/case35-h19-8-36-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-119.json.gz" "2eb74ec87b20554714baf1146d9948716aec008b285b040f20c5a9ba402d8332" 120 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --skip-empty --ledger "$s-grouped-120.jsonl.gz" --ledger "$s-weighted-120.jsonl.gz" >/tmp/all120
s=research/results/case35-h19-8-36-mask0
timeout 240 python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-119.json.gz" d470d1a2727d4e02121c2f2ea3fc2f56fc60f778bb07f75c4e652cf74543f932 "$s-grouped-120.jsonl.gz" "$s-weighted-120.jsonl.gz" --case 8 36 0
set -eu
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
s=research/results/case35-h19-8-36-mask0
ledger=$s-grouped-120.jsonl.gz
h=$(gzip -dc "$ledger" | sha256sum | cut -d' ' -f1)
p=research/order3_case35_boundary_kernel.py
timeout 480 python -u "$p" "$ledger" "$h" "$s-boundary-kernel-120.json.gz"
timeout 480 python -u "$p" "$ledger" "$h" "$s-boundary-kernel-120.json.gz" --replay
timeout 300 python - <<'PYTEST'
import gzip,json,sys
from pathlib import Path
from itertools import combinations
from random import Random
from order3_case35_boundary_kernel import component_table, reduce_component
from order3_case35_join_spectrum import components
from order3_case35_dominated_rows import graph
from order3_case35_exact_deletion import component_kernel

def brute(rows, boundary, weights, adj):
    out = set()
    for k in range(len(rows)+1):
        for subset in combinations(rows,k):
            if all((adj[i] >> j) & 1 for i,j in combinations(subset,2)):
                out.add((tuple(sorted(set(subset)&boundary)),k,sum(weights[i] for i in subset)))
    return out

rng = Random(120)
for t in range(120):
    n=t%10
    adj=[0]*n
    for i,j in combinations(range(n),2):
        if rng.randrange(5) < t%6:
            adj[i] |= 1<<j
            adj[j] |= 1<<i
    w=[rng.randrange(5) for _ in adj]
    parts=[reduce_component(g,w,adj,None) for g in components(range(n),adj)]
    boundary={i for p in parts for i in p['boundary']}
    retained=sorted(boundary | {i for p in parts for i in p['kept']})
    assert brute(range(n),boundary,w,adj)==brute(retained,boundary,w,adj)
print('120 small graphs verified by brute force, including exact retained boundary labels',flush=True)

root=Path('research/results/case35-h19-8-36-mask0')
records=list(map(json.loads,gzip.open(str(root)+'-grouped-120.jsonl.gz')))
for floor in sorted({r[-1] for r in records}):
    ix=min((i for i,r in enumerate(records) if r[-1]==floor),key=lambda i:len(records[i][2]['packs']))
    _,w,adj=graph(records[ix])
    failures=0
    example=None
    for g in components(range(468),adj):
        order=sorted(g,key=lambda u:(-sum(u!=v and not (adj[u]>>v)&1 for v in g),u))
        boundary=order[:2]
        interior=order[2:]
        kept=component_kernel(interior,w,adj)
        original=component_table(interior,boundary,w,adj)
        folded=component_table(kept,boundary,w,adj)
        assert folded[()]==original[()]
        if original==folded:continue
        failures+=1
        if example is None:
            for trace,bits in original.items():
                small=folded[trace]
                for k,b in enumerate(bits):
                    lost=b & ~(small[k] if k<len(small) else 0)
                    if lost:
                        example=(trace,k,lost.bit_length()-1)
                        break
                if example:break
    print('line / components losing a conditional pair under interior-only reduction / first lost (trace,size,width)',ix+1,failures,example,flush=True)
PYTEST
timeout 240 python - <<'PYREPLACE'
import gzip
import json
from pathlib import Path
from order3_case35_dominated_rows import graph
from order3_case35_join_spectrum import spectrum
from order3_case35_packing_capacity import BASE, POS, packing, prune_sources, check_record
from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_masked_point_pairs import supply_test

s = Path('research/results/case35-h19-8-36-mask0')
records = list(map(json.loads, gzip.open(str(s)+'-grouped-120.jsonl.gz')))
results = json.load(gzip.open(str(s)+'-boundary-kernel-120.json.gz'))
f = Path(str(s)+'-postmask-frontier-119.json.gz')
left,right = frontier(f,'d470d1a2727d4e02121c2f2ea3fc2f56fc60f778bb07f75c4e652cf74543f932')
for line,parts in results.items():
    r = records[int(line)-1]
    a,b = map(lambda x:int(x,16),r[:2])
    sources = prune_sources([*BASE,a,b])
    _,weights,adj = graph(r)
    original = [j for j,_ in r[2]['packs']]
    external = {j for p in parts for j in p['boundary']}
    trace = sorted(external.intersection(original))
    kept = [u for p in parts for u in p['kept'] if all(adj[u]>>v&1 for v in trace)]
    table,pick = spectrum(kept,weights,adj)
    k = len(original)-len(trace)
    z = sum(weights[u] for u in original if u not in external)
    assert table[k]>>z&1
    rows = trace + pick(k,z)
    assert len(set(rows)) == len(original) and external.intersection(rows)==set(trace)
    assert sum(weights[u] for u in rows)==sum(weights[u] for u in original)
    def packs(ids):
        return [[j,packing(tuple(sorted({s & POS for s in sources if not s>>(52+j)&1 and (s&POS).bit_count()>1})))] for j in ids]
    rank = check_record((a,b,dict(r[2],packs=packs(rows)),None))
    print('original and substituted floor', r[-1], rank[-1], flush=True)
    covered = supply_test([rank],36,8,0)
    print('line / rows / fixed chosen boundary / substituted rows / total width / floor / covered products',
          line,len(rows),len(trace),len(set(rows)-set(original)),sum(weights[u] for u in rows),
          rank[-1],sum(map(covered,left|right)),flush=True)
PYREPLACE
timeout 180 python - <<'PYMAX'
import gzip
import json
from pathlib import Path
from order3_case35_dominated_rows import graph
from order3_case35_join_spectrum import spectrum
from order3_case35_packing_capacity import BASE, POS, packing, prune_sources, check_record
from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_masked_point_pairs import supply_test

s = Path('research/results/case35-h19-8-36-mask0')
records = list(map(json.loads, gzip.open(str(s)+'-grouped-120.jsonl.gz')))
results = json.load(gzip.open(str(s)+'-boundary-kernel-120.json.gz'))
f = Path(str(s)+'-postmask-frontier-119.json.gz')
left,right = frontier(f,'d470d1a2727d4e02121c2f2ea3fc2f56fc60f778bb07f75c4e652cf74543f932')
for line,parts in results.items():
    if int(line)!=40: continue
    r = records[int(line)-1]
    a,b = map(lambda x:int(x,16),r[:2])
    sources = prune_sources([*BASE,a,b])
    _,weights,adj = graph(r)
    original = [j for j,_ in r[2]['packs']]
    external = {j for p in parts for j in p['boundary']}
    trace = sorted(external.intersection(original))
    kept = [u for p in parts for u in p['kept'] if all(adj[u]>>v&1 for v in trace)]
    table,pick = spectrum(kept,weights,adj)
    k = len(original)-len(trace)
    z = table[k].bit_length()-1
    assert table[k]>>z&1
    rows = trace + pick(k,z)
    assert len(set(rows)) == len(original) and external.intersection(rows)==set(trace)
    assert sum(weights[u] for u in rows)>=sum(weights[u] for u in original)
    def packs(ids):
        return [[j,packing(tuple(sorted({s & POS for s in sources if not s>>(52+j)&1 and (s&POS).bit_count()>1})))] for j in ids]
    rank = check_record((a,b,dict(r[2],packs=packs(rows)),None))
    print('original and substituted floor', r[-1], rank[-1], flush=True)
    covered = supply_test([rank],36,8,0)
    print('line / rows / fixed chosen boundary / substituted rows / total width / floor / covered products',
          line,len(rows),len(trace),len(set(rows)-set(original)),sum(weights[u] for u in rows),
          rank[-1],sum(map(covered,left|right)),flush=True)
PYMAX
timeout 180 python - <<'PYDISJOINT'
from pathlib import Path
import gzip,json
from order3_case35_grouped_prefix_frontier import frontier,verify
from order3_case35_h19_masked_point_pairs import supply_test
p=Path('research/results/case35-h19-8-36-mask0')
left,right=frontier(Path(str(p)+'-postmask-frontier-119.json.gz'),'d470d1a2727d4e02121c2f2ea3fc2f56fc60f778bb07f75c4e652cf74543f932')
covers=[supply_test([verify(json.loads(line))],36,8,0) for line in gzip.open(str(p)+'-grouped-120.jsonl.gz')]
def ids(product):
    return frozenset(i+1 for i,covered in enumerate(covers) if covered(product))
used=set()
packing=[]
for col in sorted(left|right,key=lambda c:(len(ids(c)),c)):
    clause=ids(col)
    assert clause
    if not used.intersection(clause):
        used.update(clause)
        packing.append((hex(col),sorted(clause)))
for col,lines in packing:
    assert sorted(ids(int(col,16)))==lines
assert sum(len(c) for _,c in packing)==len(used)
print('pairwise disjoint nonempty donor sets',len(packing))
if len(packing)==40:
    data=json.dumps(packing,separators=(',',':')).encode()
    Path(str(p)+'-subcover-packing-120.json.gz').write_bytes(gzip.compress(data,mtime=0))
PYDISJOINT
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 node tools/check-lean.mjs lean/PEqualNP/Research/PlanePackingBoundaryReplacement.lean research/statements/PlanePackingBoundaryReplacement.txt check
```

SHA-256 values of decompressed archives

```text
1cd9bb0697de86402dc958968220268369764b862b2952aa27b8ae994af1c562  case35-h19-8-36-mask0-boundary-kernel-120.json.gz
b29a814302ec19616e1c9f97a16ab56904fe59161811547137463206b5368eb1  case35-h19-8-36-mask0-grouped-120.jsonl.gz
7f105ce5530bbcf0f10ad76effab98b6b6cc32359b04602dd90ba1c72dd88ee2  case35-h19-8-36-mask0-subcover-packing-120.json.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-8-36-mask0-weighted-120.jsonl.gz
173a9e94e717b4b541ddb18bf5eadd7b7ef15c685cd3b463fdc91cef08e4a168  case35-h19-8-43-mask0-postmask-frontier-120.json.gz
b1db8da54cf217c9deee4bdffec92b471d96579ccc3c7bdebf5d25a9a28b78df  case35-h19-postmask-ranks-120.json.gz
```
