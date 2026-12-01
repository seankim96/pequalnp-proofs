# L-meta-2625 · checkpoint 117 · unguarded OR(5,43)

Parent e7aa9c88781fee38709828d8ed3ac68f2e9d108f on research/circuit-lower-bounds. The project map returned 2026-12-01T05:26:31.296Z [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]. Desk paused, holding zero under seankim96. No lease to renew or release. 162 fork refs inspected, no open upstream PR by the author. #7762 and #8170 are merged with ACCEPTED checker comments and no actionable changes. Current upstream head 1018c27d2e54ab7c1838b094685f2de14388f9e5. This auxiliary theorem is preserved as a one-file fork contribution. The desk issued no matching unit or authorized cut.

## Scope and evidence

Fix the case 35 prefix in the SAT command below, ending in AND(3,15), OR(12,42), OR(5,43). The third OR has mask zero. Assume exactly nineteen ANDs reading guard 32, ten ordinary ANDs, and at most nineteen suffix ORs. The sixth ordinary AND starts with 195 independent and 30 dependent product columns, two common to both, hence 223 distinct and 91 maximal. Four workers form groups of up to four maximal representatives, bisecting failed groups. Each record is checked by integer replay against the 52 positive and 468 negative rows. The weighted discovery fallback uses single-thread MILP with a twelve-second budget per model where needed. Floors of at least 20 exclude products within these budgets. The final residual is empty. The separate physical-prefix CaDiCaL search allows at least nineteen guard reads, uses a 180-second wall budget, all positives and the listed negative seeds. The timeout is UNKNOWN. Unrestricted 63-gate feasibility remains open.

## Dominated rows preserve the entire size/width profile

In the compatibility graph suppose u and v are different and incompatible, v has at least the weight of u, and every live neighbor of u is also a neighbor of v. In any clique containing u, vertex v must be absent. Erase u and insert v. Each other vertex remains adjacent, cardinality is unchanged, and total weight cannot decrease. Cliques omitting u remain available. PlanePackingDominatedRow formalizes the witness transformation on arbitrary finite live sets for symmetric relations and natural weights. Since every clique after deletion was already feasible, the best width at each fixed cardinality is preserved. The Lean checker validated the witness transformation against the archived statement. The numerical application and circuit-floor verification are separate integer computations.

We build the incompatibility complement as a symmetric packing graph on 468 rows, without loops in neighborhood sets. Weights are the packing widths on positive flags. Every deletion and its distinct replacement is archived, and replay checks both are live, the missing edge, neighborhood inclusion and the weight comparison before applying it. We also computed the exact attainable width at every size on both the reduced and original graph by component dynamic programming, with no solver or node cutoff. We lift the reduced witnesses back to original row IDs and verify each edge, size and width. The simple pool is one-based grouped ledger entry 18. The next 3 pools come from the weighted ledger. Floor replay uses the original port/guard evidence with the new packing witnesses. Product counts for different pools can overlap. An independent finite check extracted the conflict core of the reduced graph, the vertices with at least one missing edge to another live row. Any subset of the remaining universal rows is compatible with every core clique. At each cardinality their best attainable weight is a sorted prefix sum. We enumerated every subset of each small core, discarded incompatible subsets and compared the resulting full size profile to the archive.

Pinned Lean 4.36.0, repository checker in check mode at 28164b458838a782a295f813b2160036f737cbe7. Single-file commit 06350394ebc67a060b1a88679bf8b6d6f62fee4c. For the column census, earlier closed columns are inherited from checkpoint 116: its authenticated ranks remain in the expanded donor set. The resumed computation verifies the previous aggregate (1599 covered, 986 residual, 860 maximal) and its next column before checking the new column. The command below can instead replay the historical columns in full.

```text
ACCEPTED (check): PEqualNP.Research.PlanePackingDominatedRow; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2149 constants
PlanePackingDominatedRow 95 verified source hashes
group size, passed: [((3, False), 1), ((4, False), 19), ((4, True), 3)]
group size, passed: [((1, True), 1), ((2, False), 20), ((2, True), 19)]
group size, passed: [((1, False), 3), ((1, True), 37)]
floor histogram [(20, 21), (21, 39)]
independent, dependent, union, maximal 0 13 13 3 9d0fbadf4ca7b4198bd1f164fb8bdc67a4a949a3ce9c1c4af562572d458a7cf7
0x1000200600 MILP statuses [(129, -8, 0)] floor 20
0x1000040600 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0x240600 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2)] floor 20
floor histogram [(20, 3)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(5,43) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
pool / removed / retained / largest clique / widths matched 1 325 143 140 141
pool / removed / retained / largest clique / widths matched 2 333 135 135 136
pool / removed / retained / largest clique / widths matched 3 345 123 123 124
pool / removed / retained / largest clique / widths matched 4 339 129 128 129
input rows / folded witness rows / packing width / OR floor / distinct products 140 129 2228 21 4
input rows / folded witness rows / packing width / OR floor / distinct products 135 129 2219 20 4
input rows / folded witness rows / packing width / OR floor / distinct products 123 97 1692 20 12
input rows / folded witness rows / packing width / OR floor / distinct products 128 97 1700 20 12
universal rows / conflict-core rows / tested subsets / feasible subsets 136 7 128 40
universal rows / conflict-core rows / tested subsets / feasible subsets 135 0 1 1
universal rows / conflict-core rows / tested subsets / feasible subsets 123 0 1 1
universal rows / conflict-core rows / tested subsets / feasible subsets 125 4 16 9
case35-h19-5-43-mask0-grouped-117.jsonl.gz [(20, 21), (21, 39)]
case35-h19-5-43-mask0-weighted-117.jsonl.gz [(20, 3)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (5, 43, 0) 2652 332713 0 0 0
ranks / sha256 10950 93b41e17d3cc921e048867e8f9e4e33903e463b0916f259382624dd2fc036db1
covered / residual / maximal 1601 984 859
mask / distinct / distinct missing / layouts missing 0 969 806 809
mask / distinct / distinct missing / layouts missing 1 897 212 232
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (6, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2648 331658 243 79 19 95 48 adb151429d1c1e6b9c2c82bbc4d2ae4e926b7ce4d74af36e2cec12f45ce4dda3
survivors with marginal but no common-pool coverage 0
products / available certificates / minimum 223 63 63
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
```

## Reproduction

Run from the research checkout. Set CADICAL to the pinned binary. Run check-lean in the upstream checkout with the proof and the recorded statement available at the indicated paths.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 5 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit117.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-5-43-mask0-postmask-frontier-116.json.gz
h=db95213bf88f680dae183dc83b20aeff3e82c95abcf2d9aa7adbb7ba75c1ff88
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-5-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-117.jsonl.gz" --pair 5 43 --mask 0 >/tmp/disc117
python -u "$p" verify "$f" "$h" "$s-grouped-117.jsonl.gz" --pair 5 43 --mask 0 --output /tmp/left117.gz >/tmp/ver117
h=$(gzip -dc /tmp/left117.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left117.gz "$h" "$s-weighted-117.jsonl.gz" --pair 5 43 --mask 0 >/tmp/wgt117
python -u "$p" verify /tmp/left117.gz "$h" "$s-weighted-117.jsonl.gz" --pair 5 43 --mask 0 --output /tmp/last117.gz >/tmp/end117
set -eu
r=research/results
s=$r/case35-h19-5-43-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-116.json.gz" "66c6428c1f02086c0f98c744d322df91ca0a97d97d96840255c61ac19a3647b5" 117 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --skip-empty --ledger "$s-grouped-117.jsonl.gz" --ledger "$s-weighted-117.jsonl.gz" >/tmp/all117
python - <<'PYPOOL'
import gzip,json
from pathlib import Path
s='research/results/case35-h19-5-43-mask0'
g=[json.loads(l) for l in gzip.open(s+'-grouped-117.jsonl.gz','rt')]
w=[json.loads(l) for l in gzip.open(s+'-weighted-117.jsonl.gz','rt')]
i=max(range(len(g)),key=lambda j:(g[j][-1],-len(g[j][2]['packs'])))
with gzip.open('/tmp/pools117.gz','wt') as out:
 for r in [g[i], *w]:print(json.dumps(r),file=out)
print(i+1,len(w))

PYPOOL
export OPENBLAS_NUM_THREADS=1 PYTHONPATH=research
python research/order3_case35_dominated_rows.py /tmp/pools117.gz research/results/case35-h19-5-43-mask0-dominated-117.json.gz --replay
python - <<'PYFLOOR'
import gzip
import json
from pathlib import Path
from order3_case35_dominated_rows import graph, width_profile
from order3_case35_packing_capacity import BASE, POS, packing, prune_sources, check_record, repeated_weight, min_or_weight
from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_masked_point_pairs import supply_test

root = Path('research/results')
prefix = 'case35-h19-5-43-mask0'
proofs = json.load(gzip.open(root/f'{prefix}-dominated-117.json.gz'))
records = [json.loads(line) for line in gzip.open('/tmp/pools117.gz','rt')]
ind,dep = frontier(root/f'{prefix}-postmask-frontier-116.json.gz','db95213bf88f680dae183dc83b20aeff3e82c95abcf2d9aa7adbb7ba75c1ff88')
for result,r in zip(proofs,records,strict=True):
    assert result['preloads']==r[:2]
    a,b = (int(s,16) for s in r[:2])
    q = prune_sources([*BASE,a,b])
    flags,weights,_ = graph(r)
    removed = {u for u,_ in result['steps']}
    ids = [u for u in range(468) if u not in removed]
    profile = width_profile(flags[ids][:,ids],[weights[u] for u in ids])
    candidates = range(129,len(profile)) if r[3] is None else range(97,min(129,len(profile)))
    def estimated(k):
        return (profile[k][0]+2*min(repeated_weight(k),min_or_weight(k,2))+k-1)//k-1
    if r[3] is not None:
        assert r[3][2] == 4
        candidates = sorted(candidates,key=lambda k:(-estimated(k),k))
    for k in candidates:
        width,small = profile[k]
        rows = [ids[j] for j in small]
        packs = [[j,packing(tuple(sorted({s & POS for s in q if not s>>(52+j)&1 and (s&POS).bit_count()>1})))] for j in rows]
        cert = dict(r[2],packs=packs)
        try:
            rank=check_record((a,b,cert,r[3]))
        except ValueError:
            continue
        if rank[-1]<r[-1]: continue
        covered = supply_test([rank],43,5,0)
        print('input rows / folded witness rows / packing width / OR floor / distinct products',len(r[2]['packs']), k, width, rank[-1],sum(map(covered,ind|dep)),flush=True)
        break
    else:
        print('no sampled replacement passed the original floor',flush=True)

PYFLOOR
python - <<'PYCORE'
import gzip,json
from order3_case35_dominated_rows import graph
from itertools import accumulate
r='research/results/case35-h19-5-43-mask0-dominated-117.json.gz'
with gzip.open('/tmp/pools117.gz','rt') as f:
 records=list(map(json.loads,f))
for cert,record in zip(json.load(gzip.open(r)),records,strict=True):
 flags,weights,nbr=graph(record)
 removed={u for u,v in cert['steps']}
 ids=set(range(468))-removed
 core=sorted(u for u in ids if any(v!=u and not flags[u,v] for v in ids))
 if len(core)>20:
  print('core exceeds brute force budget',len(core));continue
 free=sorted((weights[v] for v in ids.difference(core)),reverse=True)
 prefix=list(accumulate(free,initial=0))
 best=[-1]*(len(ids)+1)
 feasible=0
 for mask in range(1<<len(core)):
  chosen=[u for i,u in enumerate(core) if mask>>i&1]
  if any(not flags[u,v] for i,u in enumerate(chosen) for v in chosen[:i]):continue
  feasible+=1
  k=len(chosen)
  w=sum(weights[u] for u in chosen)
  for j,value in enumerate(prefix):best[k+j]=max(best[k+j],w+value)
 assert [v for v in best if v>=0]==cert['widths']
 print('universal rows / conflict-core rows / tested subsets / feasible subsets',len(free),len(core),1<<len(core),feasible,flush=True)

PYCORE
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 node tools/check-lean.mjs lean/PEqualNP/Research/PlanePackingDominatedRow.lean research/statements/PlanePackingDominatedRow.txt check
```

Decompressed SHA-256:

```text
3471a3115a746163cde9f882f368210243fce39ec1da657f21f116693e1daec9  case35-h19-5-43-mask0-dominated-117.json.gz
79005b2869c461e815b65d167c1035d9668d44c9154f6db8a07787d5a55aabf5  case35-h19-5-43-mask0-grouped-117.jsonl.gz
ab5c27f2e23aaf5ac8d9e21146f4ee1a6abde200ab7d7403782298e1be75046c  case35-h19-5-43-mask0-weighted-117.jsonl.gz
adb151429d1c1e6b9c2c82bbc4d2ae4e926b7ce4d74af36e2cec12f45ce4dda3  case35-h19-6-36-mask0-postmask-frontier-117.json.gz
93b41e17d3cc921e048867e8f9e4e33903e463b0916f259382624dd2fc036db1  case35-h19-postmask-ranks-117.json.gz
```
