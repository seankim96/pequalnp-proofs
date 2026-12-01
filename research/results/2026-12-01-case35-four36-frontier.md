# L-meta-2625 · checkpoint 114 · OR(4,36)

Starting fork head 407c8146797b9bb9235c2eccd4e826d25f5d5540. Current project export 2026-12-01T02:24:53.048Z [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]. Node 2625 remains conjectural. The desk paused new assignments with zero held by seankim96. There was no lease to renew or release. Checked 159 fork refs, no open upstream PRs by this author. PRs #7762 and #8170 are merged with ACCEPTED verdicts and no outstanding requests. Upstream checkout 171fdaccf1a30ff02da0b789c277b55df1fbca40.

## Conditional branch and budgets

Use the fixed case-35 prefix ending OR(39,40), AND(7,41), AND(3,15), OR(12,42), OR(4,36). For the third-column census assume exactly 19 guard-reading ANDs on wire 32, ten ordinary ANDs, and at most 19 suffix ORs. The input digest cff2ee35d8fc0b36d1134006e6dac5eb694f5442ece30a0e8bba98e201a115ac authenticates 203 independent and 14 dependent sixth-AND products, 217 distinct, 94 maximal. The four-worker search grouped four maximal products at a time and bisected failures. It replayed 56 integer certificates against all 52 positive and 468 negative tests. They cover 211 products. Six dependent products remained, under three maximal representatives. Additional certificates cover these six. The final census below independently rechecks both classes under this third column. The minimum subcover concerns this recorded family of certificates only.

The weighted MILP uses a 12-second budget per model and one thread. Only a replayed integer certificate excludes a product. For the three hard pools the exact maximum compatible negative packing clique sizes are 126 (0x100032000), 125 (0x100030040) and 129 (0x32040), each with companion preload 0x200. Each claimed cardinality has a clique of that size and a partition of all 468 rows into the same number of incompatible classes. All pair tests were replayed on the regenerated graph. This both explains why the 129-row simple method cannot work in the first two pools and pins down its only possible row count in the third. The finite clique and coloring routines used no search cutoff.

Using the checkpoint-113 exact width dynamic program for each short packing, the best replayed floor in the first two pools is 20 and 97 rows suffice for each. At full capacity, exact maximum widths are 2149 and 2139. In the third pool, maximizing width over all 129-row cliques gives 2210; its reconstructed certificate again yields floor 20. The color partition independently bounds that width by 2213. These maxima apply to the flag-packing widths of these specific pools. They do not optimize over alternative circuit lower-bound arguments.

Direct CaDiCaL searches kept the physical prefix and allowed at least 19 guard reads. The first had 180 seconds; the second had 120 seconds and added the 145 packing rows from grouped record 38 to its seed list. Both returned UNKNOWN and decoded no circuit. The unrestricted 63-gate lower bound remains open.

## Equality and stability of the canonical matching trace floor

For the two eight-bit matching domains from checkpoint 113, the theorem proves an exact slack identity for *every* valid word set S, including sizes outside either plateau. Write k=|S|, w for the charged weight and D=140 (all bits) or D=216 (bit 2 implies bit 0, mask 250). Then the selected weight plus D equals 4k plus two nonnegative sums: selected weight in excess of four and the missing deficit of unselected valid words lighter than four. Equality therefore holds exactly when S contains every valid light word and contains no word heavier than four. The identity bounds how many exceptions each near-minimizer may have.

As a consequence, if t=k−L, with L light words and P words of weight four, there are binomial(P,t) equality sets. Gap one either omits one weight-three word or includes one weight-five word. Its multiplicity is N3·binomial(P,t+1) + N5·binomial(P,t−1), with out-of-range binomials zero. A separate integer dynamic program keeping the two least distinct costs and their counts confirmed these formulas at every size on both plateaus. These counts concern unordered trace sets in each named domain. No circuit realizing an arbitrary optimal set is assumed.

Pinned Lean 4.36.0 checked the slack identity and equality characterization. The counts and circuit replay are separate finite computations. Comparison branch research/l-meta-2625-matching-trace-rigidity, one-file commit c4779dc30892874f10382887d5798bbc6410f5ab. The helper does not match a posted unit, and no cut lease was issued. No new upstream PR.

```text
ACCEPTED (check): PEqualNP.Research.PlaneMatchingTraceFourRigidity; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2168 constants
PlaneMatchingTraceFourRigidity 95 verified source hashes
mask / light / plateau / weight 3 / weight 5 / checked sizes 255 93 70 56 56 71
k=146 sorted (weight, subset count) [(444, 7877932561061640), (445, 1437868580033768960)]
mask / light / plateau / weight 3 / weight 5 / checked sizes 250 126 45 60 18 46
k=146 sorted (weight, subset count) [(368, 3169870830126), (369, 270309864195360)]
group size, passed: [((2, True), 1), ((4, False), 21), ((4, True), 2)]
group size, passed: [((2, False), 14), ((2, True), 28)]
group size, passed: [((1, False), 3), ((1, True), 25)]
floor histogram [(20, 29), (21, 27)]
independent, dependent, union, maximal 0 6 6 3 d56b7c4253d23b7feb7b520aaf057abe4dd4486ea046066a35628781dc4095f7
0x100032000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2)] floor 20
0x100030040 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0x32040 MILP statuses [(129, -8, 0)] floor 20
0x100032000: k=126, width=2076, floor=20, exceptional limit=4
0x100030040: k=124, width=2125, floor=20, exceptional limit=4
0x32040: k=129, width=2210, floor=20, exceptional limit=simple
floor histogram [(20, 3)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 217 59 58
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(4,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(4,36) with at least 19 ANDs reading wire 32: UNKNOWN, 200 encoded rows, 0 decoded candidates
fresh (4, 36, 0) 2650 332381 0 0 0
ranks / sha256 10775 aec2a2244eac3137e56dee97053e80477e116cf9843ccb25575f39c7a2833580
covered / residual / maximal 1595 990 862
mask / distinct / distinct missing / layouts missing 0 969 812 815
mask / distinct / distinct missing / layouts missing 1 897 212 232
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (4, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332713 105 156 35 191 67 4565c5d65b60eff9628757ec1eae6411775237573dd8890c56ca7e346cc562f8
survivors with marginal but no common-pool coverage 0
```

Resume using the next column and frontier digest above. Archive SHA-256 values refer to uncompressed bytes.

```text
7f69ee7e00ba067c7d977c50592aabd0826d4e96ee020dcfd9e8c6efc52d51f8  case35-h19-4-36-mask0-capacity-114.json.gz
ecaab43c029f3f07b83963918ef4781dac988e91413e2685282f8a98655f5c5b  case35-h19-4-36-mask0-grouped-114.jsonl.gz
775c3afd9270bc8a56bde690e89f1c4b8d7a6e2f19936f1f31dbf5d89b80c4e0  case35-h19-4-36-mask0-weighted-114.jsonl.gz
4565c5d65b60eff9628757ec1eae6411775237573dd8890c56ca7e346cc562f8  case35-h19-4-43-mask0-postmask-frontier-114.json.gz
aec2a2244eac3137e56dee97053e80477e116cf9843ccb25575f39c7a2833580  case35-h19-postmask-ranks-114.json.gz
```

## Reproduction

Run from the fork research checkout with CADICAL set to the pinned binary. Run the checker on the recorded upstream base with the saved statement.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 4 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit114.txt --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 4 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --negative-seed 19 --negative-seed 21 --negative-seed 25 --negative-seed 59 --negative-seed 161 --negative-seed 187 --negative-seed 196 --negative-seed 262 --negative-seed 321 --negative-seed 350 --negative-seed 363 --negative-seed 366 --negative-seed 367 --negative-seed 375 --negative-seed 463 --negative-seed 16 --negative-seed 46 --negative-seed 198 --negative-seed 48 --negative-seed 377 --negative-seed 62 --negative-seed 63 --negative-seed 135 --negative-seed 176 --negative-seed 200 --negative-seed 379 --negative-seed 224 --negative-seed 104 --negative-seed 106 --negative-seed 213 --negative-seed 263 --negative-seed 280 --negative-seed 314 --negative-seed 325 --negative-seed 360 --negative-seed 368 --negative-seed 370 --negative-seed 407 --negative-seed 413 --negative-seed 142 --negative-seed 143 --negative-seed 427 --negative-seed 1 --negative-seed 3 --negative-seed 7 --negative-seed 9 --negative-seed 34 --negative-seed 43 --negative-seed 44 --negative-seed 55 --negative-seed 40 --negative-seed 49 --negative-seed 166 --negative-seed 195 --negative-seed 239 --negative-seed 245 --negative-seed 250 --negative-seed 275 --negative-seed 287 --negative-seed 285 --negative-seed 320 --negative-seed 344 --negative-seed 348 --negative-seed 371 --negative-seed 441 --negative-seed 2 --negative-seed 173 --negative-seed 4 --negative-seed 15 --negative-seed 64 --negative-seed 42 --negative-seed 68 --negative-seed 83 --negative-seed 127 --negative-seed 156 --negative-seed 165 --negative-seed 158 --negative-seed 159 --negative-seed 153 --negative-seed 190 --negative-seed 193 --negative-seed 5 --negative-seed 204 --negative-seed 47 --negative-seed 181 --negative-seed 51 --negative-seed 268 --negative-seed 171 --negative-seed 272 --negative-seed 333 --negative-seed 454 --negative-seed 311 --negative-seed 328 --negative-seed 278 --negative-seed 347 --negative-seed 378 --negative-seed 53 --negative-seed 432 --negative-seed 436 --negative-seed 141 --negative-seed 13 --negative-seed 121 --negative-seed 116 --negative-seed 123 --negative-seed 138 --negative-seed 146 --negative-seed 140 --negative-seed 402 --negative-seed 154 --negative-seed 197 --negative-seed 277 --negative-seed 419 --negative-seed 234 --negative-seed 243 --negative-seed 24 --negative-seed 8 --negative-seed 274 --negative-seed 392 --negative-seed 74 --negative-seed 11 --negative-seed 76 --negative-seed 75 --negative-seed 78 --negative-seed 119 --negative-seed 299 --negative-seed 118 --negative-seed 126 --negative-seed 221 --negative-seed 98 --negative-seed 69 --negative-seed 260 --negative-seed 445 --negative-seed 448 --negative-seed 270 --negative-seed 458 --negative-seed 281 --negative-seed 73 --negative-seed 71 --negative-seed 214 --negative-seed 103 --negative-seed 282 --negative-seed 303 --negative-seed 232 --negative-seed 337 --negative-seed 112 --seconds 120 --witness /tmp/circuit114b.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-4-36-mask0-postmask-frontier-113.json.gz
h=cff2ee35d8fc0b36d1134006e6dac5eb694f5442ece30a0e8bba98e201a115ac
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-4-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-114.jsonl.gz" --pair 4 36 --mask 0 >/tmp/disc114
python -u "$p" verify "$f" "$h" "$s-grouped-114.jsonl.gz" --pair 4 36 --mask 0 --output /tmp/left114.gz >/tmp/ver114
h=$(gzip -dc /tmp/left114.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left114.gz "$h" "$s-weighted-114.jsonl.gz" --pair 4 36 --mask 0 >/tmp/wgt114
python -u "$p" verify /tmp/left114.gz "$h" "$s-weighted-114.jsonl.gz" --pair 4 36 --mask 0 --output /tmp/last114.gz >/tmp/end114
if grep -q 'union, maximal 0 0 0 0' /tmp/end114; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-113.json.gz" "828bda74ca178d2fb8f3beb7b403eddf7b7f517235815fbccb894cf28bde4dc8" 114 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --skip-empty --ledger "$s-grouped-114.jsonl.gz" --ledger "$s-weighted-114.jsonl.gz" >/tmp/all114
fi
python research/order3_case35_masked_certificate_cover.py "$f" cff2ee35d8fc0b36d1134006e6dac5eb694f5442ece30a0e8bba98e201a115ac "$s-grouped-114.jsonl.gz" "$s-weighted-114.jsonl.gz" --case 4 36 0
python research/order3_matching_trace_first_gap.py
PYTHONPATH=research python - <<'PYCHECK'
import gzip,json
from order3_case35_packing_capacity import BASE, prune_sources, witness_graph, check
for r in json.load(gzip.open('research/results/case35-h19-4-36-mask0-capacity-114.json.gz','rt')):
    a,b = [int(x,16) for x in r['preloads']]
    check(witness_graph(prune_sources([*BASE,a,b])),r['rows'],r['colors'])
    assert len(r['rows']) == len(r['colors'])
    from pathlib import Path
    Path('/tmp/cap114-'+str(['0x100032000','0x100030040','0x32040'].index(r['preloads'][1])+1)+'.json').write_text(json.dumps(r))
PYCHECK
p=research/results/case35-h19-4-36-mask0-weighted-114.jsonl.gz
for i in 1 2; do OPENBLAS_NUM_THREADS=1 python research/order3_case35_packing_capacity.py "$p" "$i" --replay "/tmp/cap114-$i.json" --short-profile; done
PYTHONPATH=research OPENBLAS_NUM_THREADS=1 python - <<'PYWIDTH'
from order3_case35_packing_capacity import *
rec=json.loads(gzip.open(next(Path('research/results').glob('*weighted-114.jsonl.gz')),'rt').readlines()[2])
a,b=(int(v,16) for v in rec[:2])
q=prune_sources([*BASE,a,b]); g=witness_graph(q)
packs=[packing(tuple(sorted({v & POS for v in q if not v>>(52+j)&1 and (v&POS).bit_count()>1}))) for j in range(468)]
weights=list(map(len,packs))
p=width_profile(g,weights)
width,rows=p[-1]
cap=json.loads(Path('/tmp/cap114-3.json').read_text())['colors']
print('third pool / k / exact max width / color cap',rec[1],len(rows),width,sum(max(weights[j] for j in c) for c in cap))
cert=dict(rec[2],packs=[[j,packs[j]] for j in rows])
print('exact max-width witness replayed floor',check_record((a,b,cert,None))[-1])
PYWIDTH
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneMatchingTraceFourRigidity.lean research/statements/PlaneMatchingTraceFourRigidity.txt check
```
