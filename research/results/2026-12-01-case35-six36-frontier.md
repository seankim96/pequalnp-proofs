# L-meta-2625 · checkpoint 118 · OR(6,36)

Parent 8a993305bc3d3a13d56a93a53ff30f056155cbca. The December 1 project export returned 2026-12-01T06:25:55.520Z [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]. The desk paused fresh assignments and reported no holdings for seankim96. No lease was issued, renewed or released. There were 163 fork heads and zero open upstream PRs by this author. PRs #7762 and #8170 are merged with ACCEPTED checker comments and no pending action. The observed upstream head was d81375958d0223c894effd0b7e067f29f1249b71. No new upstream PR was opened because the research lemma has no matching desk assignment or authorized cut.

## Conditional circuit result

In case 35 fix the physical prefix given in the SAT command, ending at unguarded OR(6,36). The conditional census uses exactly nineteen ANDs reading wire 32, ten ordinary ANDs and at most nineteen suffix ORs. The authenticated sixth-ordinary-AND frontier includes 79 independent and 19 dependent products, with three in both families: 95 distinct columns and 48 maximal representatives. Integer replay on the 52 positive and 468 negative rows excludes every candidate. Twelve grouped certificates have suffix OR floor 20 and two have floor 21. All fourteen are necessary within this ledger. Discovery used four workers, groups of four with bisection on failure. The weighted fallback had zero residual products, so ran no MILP models. The separate direct CaDiCaL experiment allows at least nineteen guard reads and tests all positives with the indicated negative seeds. Its wall budget was 180 seconds and its verdict was UNKNOWN. Unrestricted 63-gate feasibility remains open.

The successor census preserves previously closed columns because adding certificates can only enlarge the available donor set. It verified the parent cover counts 1601/984/859 and the expected successor, then recomputed this column and the next nonempty frontier. The full historical rerun command is included below.

## Exact cardinality and width across a complete join

PlanePackingJoinProfile proves an equivalence for two disjoint finite vertex sets with every cross pair compatible in both directions. A clique of exact cardinality k and weight z exists in their union iff cliques in the two parts have cardinalities adding to k and weights adding to z. In one direction intersect the clique with both sides; in the other direction unite the two cliques. No symmetry assumption is needed within a part. The repository-pinned Lean 4.36.0 checker validated the theorem against the recorded research statement at base 28164b458838a782a295f813b2160036f737cbe7. Its one-file fork commit is d6a094efd0ec9aa91e2e1aa6cb479ecbf308b850.

For the two floor-21 records and one floor-20 record with the shortest input packing, compute the complete spectrum of attainable (cardinality,width) pairs among the 468 negative rows. Conflict components form complete joins in the compatibility graph. Within each component a pivot recurrence takes or omits a row; across components exact sizes and weights add. Bits encode attainable widths separately at each cardinality. Repeat after the dominated-row eliminations from checkpoint 117. Every reduced pair remains attainable in the original and every cardinality maximum is preserved, but many nonmaximal widths disappear. The archives contain the two spectra, each ordered elimination and an explicit original clique for the largest lost weight at the largest affected cardinality.

We cross-checked the spectra and every recovered witness against exhaustive enumeration on 100 small graphs, including zero weights and the empty graph. The full-size measurements were regenerated from the archived input in a separate replay (300-second budget each for discovery and replay). We independently checked each lost example at capacity: on the reduced graph enumerate all minimum vertex covers of the incompatibility edges by branching on either endpoint of an uncovered edge, stopping at retained-vertices minus claimed capacity. Their complements are exactly the largest compatible row sets. Their attained weights rule out the reported lost value; direct pair and weight tests validate the original witness. These are packing subproblem results. Only the separate circuit-floor certificates give the restricted circuit exclusion above.

```text
ACCEPTED (check): PEqualNP.Research.PlanePackingJoinProfile; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2149 constants
PlanePackingJoinProfile 95 verified source hashes
group size, passed: [((4, False), 2), ((4, True), 10)]
group size, passed: [((2, True), 4)]
floor histogram [(20, 12), (21, 2)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 95 14 14
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(6,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
folds / capacity / original pairs / reduced pairs / lost / largest-size loss 317 147 29983 10526 19457 [147, 2506]
folds / capacity / original pairs / reduced pairs / lost / largest-size loss 315 148 30053 11104 18949 [148, 2512]
folds / capacity / original pairs / reduced pairs / lost / largest-size loss 330 137 26424 8567 17857 [137, 2326]
ledger line / deleted vertices budget / maximum cliques / attainable weights at capacity / lost weight 11 4 1 [2507] 2506
ledger line / deleted vertices budget / maximum cliques / attainable weights at capacity / lost weight 13 5 3 [2513, 2514] 2512
ledger line / deleted vertices budget / maximum cliques / attainable weights at capacity / lost weight 4 1 1 [2327] 2326
case35-h19-6-36-mask0-grouped-118.jsonl.gz [(20, 12), (21, 2)]
case35-h19-6-36-mask0-weighted-118.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (6, 36, 0) 2648 331658 0 0 0
ranks / sha256 10964 f5072b7008124486ba9e7df98ea5146eae5aee475f6daa4fccbdffebd18540e9
covered / residual / maximal 1603 982 858
mask / distinct / distinct missing / layouts missing 0 969 804 807
mask / distinct / distinct missing / layouts missing 1 897 210 230
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (6, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332048 231 91 21 106 45 4d712550ff18dd78be76925282b3ec74da94bbcfb4ed2e585b5eb45437b27556
survivors with marginal but no common-pool coverage 0
```

## Reproduction

Set CADICAL to the solver supplied with the pinned toolchain. Use the research checkout for Python and the recorded upstream checker base with the proof and statement at the indicated paths for Lean.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 6 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit118.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-6-36-mask0-postmask-frontier-117.json.gz
h=adb151429d1c1e6b9c2c82bbc4d2ae4e926b7ce4d74af36e2cec12f45ce4dda3
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-6-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-118.jsonl.gz" --pair 6 36 --mask 0 >/tmp/disc118
python -u "$p" verify "$f" "$h" "$s-grouped-118.jsonl.gz" --pair 6 36 --mask 0 --output /tmp/left118.gz >/tmp/ver118
h=$(gzip -dc /tmp/left118.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left118.gz "$h" "$s-weighted-118.jsonl.gz" --pair 6 36 --mask 0 >/tmp/wgt118
python -u "$p" verify /tmp/left118.gz "$h" "$s-weighted-118.jsonl.gz" --pair 6 36 --mask 0 --output /tmp/last118.gz >/tmp/end118
set -eu
r=research/results
s=$r/case35-h19-6-36-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-117.json.gz" "93b41e17d3cc921e048867e8f9e4e33903e463b0916f259382624dd2fc036db1" 118 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --skip-empty --ledger "$s-grouped-118.jsonl.gz" --ledger "$s-weighted-118.jsonl.gz" >/tmp/all118
s=research/results/case35-h19-6-36-mask0
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-117.json.gz" adb151429d1c1e6b9c2c82bbc4d2ae4e926b7ce4d74af36e2cec12f45ce4dda3 "$s-grouped-118.jsonl.gz" "$s-weighted-118.jsonl.gz" --case 6 36 0
export OPENBLAS_NUM_THREADS=1 PYTHONPATH=research
timeout 300 python research/order3_case35_join_spectrum.py "$s-grouped-118.jsonl.gz" 70bf8ef73e81527eb7ce9f99020ce3b2da06d9a240c7501000172ad26abe3027 "$s-join-spectrum-118.json.gz" --replay
python - <<'PYCAP'
import gzip,json
from pathlib import Path
from order3_case35_dominated_rows import graph, eligible
from order3_case35_join_spectrum import values
root=Path('research/results')
prefix='case35-h19-6-36-mask0'
rows=[json.loads(line) for line in gzip.open(root/f'{prefix}-grouped-118.jsonl.gz','rt')]
for line,data in json.load(gzip.open(root/f'{prefix}-join-spectrum-118.json.gz')):
    _,weights,adj=graph(rows[line-1])
    live=(1<<len(weights))-1
    for u,v in data['folds']:
        assert eligible(u,v,live,weights,adj)
        live ^= 1<<u
    ids=list(values(live))
    edges=[(u,v) for j,u in enumerate(ids) for v in ids[:j] if not adj[u]>>v&1]
    capacity=len(data['reduced'])-1
    budget=len(ids)-capacity
    covers=set()
    def visit(chosen):
        edge=next(((u,v) for u,v in edges if u not in chosen and v not in chosen),None)
        if edge is None:
            if len(chosen)<budget:raise ValueError('claimed capacity too small')
            covers.add(frozenset(chosen))
        elif len(chosen)<budget:
            for u in edge:visit(chosen|{u})
    visit(set())
    widths={sum(weights[u] for u in ids if u not in cover) for cover in covers}
    assert widths and widths==set(values(int(data['reduced'][-1],16)))
    k,z,chosen=data['lost_example']
    assert k==capacity and z not in widths and len(set(chosen))==len(chosen)==k
    assert sum(weights[u] for u in chosen)==z and all(adj[u]>>v&1 for i,u in enumerate(chosen) for v in chosen[:i])
    print('ledger line / deleted vertices budget / maximum cliques / attainable weights at capacity / lost weight',
          line,budget,len(covers),sorted(widths),z,flush=True)

PYCAP
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 node tools/check-lean.mjs lean/PEqualNP/Research/PlanePackingJoinProfile.lean research/statements/PlanePackingJoinProfile.txt check
```

SHA-256 values of decompressed JSON / JSONL:

```text
70bf8ef73e81527eb7ce9f99020ce3b2da06d9a240c7501000172ad26abe3027  case35-h19-6-36-mask0-grouped-118.jsonl.gz
d144473a6e83b758db4c78672c5336f36d07fec80cc68753a0500dcc18b18dbd  case35-h19-6-36-mask0-join-spectrum-118.json.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-6-36-mask0-weighted-118.jsonl.gz
4d712550ff18dd78be76925282b3ec74da94bbcfb4ed2e585b5eb45437b27556  case35-h19-6-43-mask0-postmask-frontier-118.json.gz
f5072b7008124486ba9e7df98ea5146eae5aee475f6daa4fccbdffebd18540e9  case35-h19-postmask-ranks-118.json.gz
```
