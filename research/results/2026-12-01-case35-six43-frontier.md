# L-meta-2625 · checkpoint 119 · OR(6,43)

Parent 192cff6683de924f54c5cd8eec4081f405f9ca8b. The project export at 2026-12-01T07:28:54.067Z lists 2625 as a conjecture. The desk paused new assignments, with zero leases held by seankim96. No lease was issued or released. The author had no open upstream PRs. Both #7762 and #8170 are merged with ACCEPTED checker comments. The fork had 164 heads before publication. The observed upstream main was a87071e5cda60db6770b8224eab21fe57c820c6d. The desk has no posted assignment or authorized cut for this standalone lemma, so the one-file contribution is preserved on the fork.

## Restricted circuit exclusion

Fix the physical prefix in the SAT command below, including unguarded OR(6,43). The integer certificate reduction assumes exactly nineteen ANDs reading wire 32, ten ordinary ANDs, and a suffix budget of nineteen ORs. The inherited sixth-ordinary-AND frontier comprises 91 independent products and 21 dependent products with six in both sets, giving 106 distinct products and 45 maximal representatives. Replay against the 52 positive and 468 negative rows gives suffix OR floors 20 or 21 and eliminates all 106. Four workers attempted groups of four, bisecting failed groups. The weighted fallback had no remaining products. Of the 18 successful certificates, the minimum size of a subcover drawn from this ledger is 16.

The separate 180-second CaDiCaL run allows at least nineteen guard reads. Its final encoding had 59 rows and it decoded zero candidate circuits. Verdict UNKNOWN. The integer exclusion above applies only under its stated restrictions. The unrestricted 63-gate question remains open.

The successor census verified the parent counts of 1,603 covered, 982 residual and 858 maximal columns. Previously cleared cases remain covered as verified ranks are added. Recomputing the current case and the next candidate gives 1,605 covered, 980 residual, 857 maximal. Next is unguarded OR(8,36), with 230 distinct sixth-AND products and 104 maximal representatives. The commands below include the full historical census replay.

## Exact deletion of a packing row

PlanePackingExactDeletion gives a necessary and sufficient condition for deleting a vertex v while preserving every attainable pair of clique size and total natural weight. For each clique among v's mutual neighbors in the remaining graph, its size plus one and its weight plus w(v) must already be realizable in that remaining graph. The proof permits directed compatibility and weight zero. The Lean 4.36.0 project checker verified the theorem against the recorded research statement on checker base 28164b458838a782a295f813b2160036f737cbe7. The verifier source, build scripts, toolchain pin, Lake manifest and definitions tree match the observed upstream main. Single-file fork commit cbadffd28c794f8e4cdafd58107a4636da6a48ac.

Apply the criterion separately within each original conflict component of each 468-row graph. Visit vertices in descending conflict degree with row ID as a tie-break. Delete when all size/weight pairs contributed by taking the vertex are present when it is omitted. Every retained row has an explicit witness pair lost upon deletion within its component. This is a local irredundancy claim. The archive includes retained row IDs, local witnesses, the complete global spectrum, and explicit compatible row sets for every attained width at capacity. Replay recomputes both induced spectra and checks every capacity witness. The budget was 360 seconds per archive generation and per replay.

| OR operands | Ledger line | Original OR floor | Retained rows | Exact pairs | Maximum rows | Widths at maximum |
|---|---:|---:|---:|---:|---:|---:|
| 6-36 | 11 | 21 | 300 | 29983 | 147 | 183 |
| 6-43 | 6 | 20 | 256 | 23333 | 132 | 146 |
| 6-43 | 13 | 21 | 294 | 28097 | 142 | 180 |

For OR(6,36) line 11, checkpoint 118's optimum-preserving fold lost width 2506 at capacity 147. The new retained set realizes (147,2506) and reproduces the entire original spectrum bit for bit. For OR(6,43) we also reconstructed the maximum width at cardinality 129 for each sampled line, recomputed its row packings and submitted the substituted rows to the original integer floor checker. Both shorter witnesses attain the original floors. The product counts below are individual coverages of the same 106-product frontier. The graph and circuit computations were performed in Python. The project checker verdict refers to the general deletion theorem.

```text
ACCEPTED (check): PEqualNP.Research.PlanePackingExactDeletion; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2148 constants
PlanePackingExactDeletion 95 verified source hashes
group size, passed: [((1, True), 1), ((4, False), 5), ((4, True), 6)]
group size, passed: [((2, False), 1), ((2, True), 9)]
group size, passed: [((1, True), 2)]
floor histogram [(20, 9), (21, 9)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 106 18 16
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(6,43) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
200 deterministic small graphs: exhaustive exact spectra, local irredundancy and all reconstructed witnesses agree
line / original rows / new rows / width / OR floor / products 6 132 129 2187 20 20
line / original rows / new rows / width / OR floor / products 13 142 129 2217 21 6
case35-h19-6-43-mask0-grouped-119.jsonl.gz [(20, 9), (21, 9)]
case35-h19-6-43-mask0-weighted-119.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (6, 43, 0) 2650 332048 0 0 0
ranks / sha256 10982 2eb74ec87b20554714baf1146d9948716aec008b285b040f20c5a9ba402d8332
covered / residual / maximal 1605 980 857
mask / distinct / distinct missing / layouts missing 0 969 802 805
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (8, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332381 171 176 62 230 104 d470d1a2727d4e02121c2f2ea3fc2f56fc60f778bb07f75c4e652cf74543f932
survivors with marginal but no common-pool coverage 0
```

## Reproduction

Run from the research checkout. Set CADICAL to the executable from the pinned toolchain. For the Lean command, use the indicated checker base with the theorem and statement copied to the displayed paths.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 6 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit119.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-6-43-mask0-postmask-frontier-118.json.gz
h=4d712550ff18dd78be76925282b3ec74da94bbcfb4ed2e585b5eb45437b27556
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-6-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-119.jsonl.gz" --pair 6 43 --mask 0 >/tmp/disc119
python -u "$p" verify "$f" "$h" "$s-grouped-119.jsonl.gz" --pair 6 43 --mask 0 --output /tmp/left119.gz >/tmp/ver119
h=$(gzip -dc /tmp/left119.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left119.gz "$h" "$s-weighted-119.jsonl.gz" --pair 6 43 --mask 0 >/tmp/wgt119
python -u "$p" verify /tmp/left119.gz "$h" "$s-weighted-119.jsonl.gz" --pair 6 43 --mask 0 --output /tmp/last119.gz >/tmp/end119
set -eu
r=research/results
s=$r/case35-h19-6-43-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-118.json.gz" "f5072b7008124486ba9e7df98ea5146eae5aee475f6daa4fccbdffebd18540e9" 119 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --skip-empty --ledger "$s-grouped-119.jsonl.gz" --ledger "$s-weighted-119.jsonl.gz" >/tmp/all119
s=research/results/case35-h19-6-43-mask0
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-118.json.gz" 4d712550ff18dd78be76925282b3ec74da94bbcfb4ed2e585b5eb45437b27556 "$s-grouped-119.jsonl.gz" "$s-weighted-119.jsonl.gz" --case 6 43 0
set -eu
export OPENBLAS_NUM_THREADS=1 PYTHONPATH=research
r=research/results
for base in 6-36 6-43; do
 p=$r/case35-h19-$base-mask0
 if [ "$base" = 6-36 ]; then
  ledger=$p-grouped-118.jsonl.gz
  lines=11
 else
  ledger=$p-grouped-119.jsonl.gz
  lines=$(python - "$ledger" <<'PY'
import gzip,json,sys
r=list(map(json.loads,gzip.open(sys.argv[1],'rt')))
print(*[min((i for i,x in enumerate(r,1) if x[-1]==floor),key=lambda i:len(r[i-1][2]['packs'])) for floor in sorted({x[-1] for x in r})])
PY
)
 fi
 h=$(gzip -dc "$ledger"|sha256sum|cut -d' ' -f1)
 echo "$base $lines $h"
 timeout 360 python -u research/order3_case35_exact_deletion.py "$ledger" "$h" "$p-exact-deletion-119.json.gz" --lines $lines
 timeout 360 python -u research/order3_case35_exact_deletion.py "$ledger" "$h" "$p-exact-deletion-119.json.gz" --lines $lines --replay
done
python - <<'PYAPPLY'
import gzip
import json
from pathlib import Path
from order3_case35_dominated_rows import graph
from order3_case35_packing_capacity import BASE, POS, packing, prune_sources, check_record
from order3_case35_join_spectrum import spectrum
from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_masked_point_pairs import supply_test

root = Path('research/results')
prefix = 'case35-h19-6-43-mask0'
records = list(map(json.loads, gzip.open(root/f'{prefix}-grouped-119.jsonl.gz')))
archive = json.load(gzip.open(root/f'{prefix}-exact-deletion-119.json.gz'))
left, right = frontier(root/f'{prefix}-postmask-frontier-118.json.gz',
    '4d712550ff18dd78be76925282b3ec74da94bbcfb4ed2e585b5eb45437b27556')
for line, data in archive.items():
    r = records[int(line)-1]
    assert r[:2] == data['preloads'] and r[3] is None
    a,b = (int(s,16) for s in r[:2])
    sources = prune_sources([*BASE,a,b])
    _,weights,adj = graph(r)
    kept = [u for component in data['components'] for u in component['kept']]
    profile,trace = spectrum(kept,weights,adj)
    assert list(map(hex,profile)) == data['spectrum']
    for k in range(129,len(profile)):
        width = profile[k].bit_length()-1
        selected = trace(k,width)
        assert len(set(selected))==k and sum(weights[u] for u in selected)==width
        packs = [[j,packing(tuple(sorted({s & POS for s in sources if not s>>(52+j)&1 and (s&POS).bit_count()>1})))] for j in selected]
        try:
            rank=check_record((a,b,dict(r[2],packs=packs),None))
        except ValueError:
            continue
        if rank[-1] < r[-1]: continue
        covered = supply_test([rank],43,6,0)
        print('line / original rows / new rows / width / OR floor / products',
              line,len(r[2]['packs']),k,width,rank[-1],sum(map(covered,left|right)),flush=True)
        break
    else:
        print('no maximal-width witness of size >=129 reproduced floor on line',line,flush=True)
PYAPPLY
python - <<'PYSMALL'
from itertools import combinations
from random import Random
from order3_case35_exact_deletion import audit, component_kernel
from order3_case35_join_spectrum import components, spectrum, values
rng=Random(119)
def brute(ids,adj,w):
    return {(k,sum(w[i] for i in s)) for k in range(len(ids)+1) for s in combinations(ids,k)
            if all(adj[i]>>j&1 for i,j in combinations(s,2))}
for it in range(200):
    n=it%11
    adj=[0]*n
    for i,j in combinations(range(n),2):
        if rng.randrange(100)<it%101:
            adj[i]|=1<<j
            adj[j]|=1<<i
    w=[rng.randrange(8) for _ in adj]
    kept=[]
    for group in components(range(n),adj):
        ids=component_kernel(group,w,adj)
        assert brute(group,adj,w)==brute(ids,adj,w)
        for v,k,z in audit(group,ids,w,adj):
            assert (k,z) not in brute([u for u in ids if u!=v],adj,w)
        kept+=ids
    orig=brute(range(n),adj,w)
    assert orig==brute(kept,adj,w)
    table,trace=spectrum(kept,w,adj)
    assert {(k,z) for k,b in enumerate(table) for z in values(b)}==orig
    for k,z in orig:
        s=trace(k,z)
        assert len(set(s))==k and set(s)<=set(kept) and sum(w[i] for i in s)==z
        assert all(adj[i]>>j&1 for i,j in combinations(s,2))
print('200 deterministic small graphs: exhaustive exact spectra, local irredundancy and all reconstructed witnesses agree')
PYSMALL
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 node tools/check-lean.mjs lean/PEqualNP/Research/PlanePackingExactDeletion.lean research/statements/PlanePackingExactDeletion.txt check
```

SHA-256 of each decompressed archive

```text
99160345798d669defc7df5e700e8bfb79cb1427a762af486be26188a8acfde9  case35-h19-6-36-mask0-exact-deletion-119.json.gz
ed7bb0f8940fb2887ab0ed04e52a8070581555172e2a08958b22187ec1fe7b11  case35-h19-6-43-mask0-exact-deletion-119.json.gz
4d4ed365a1240bd926e0c145b3bc07de8fa528a5abe8ad3e7fc8a869a81ac60e  case35-h19-6-43-mask0-grouped-119.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-6-43-mask0-weighted-119.jsonl.gz
d470d1a2727d4e02121c2f2ea3fc2f56fc60f778bb07f75c4e652cf74543f932  case35-h19-8-36-mask0-postmask-frontier-119.json.gz
2eb74ec87b20554714baf1146d9948716aec008b285b040f20c5a9ba402d8332  case35-h19-postmask-ranks-119.json.gz
```
