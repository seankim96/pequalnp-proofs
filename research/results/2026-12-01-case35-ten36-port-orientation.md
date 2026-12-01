# L-meta-2625 · checkpoint 123 · unguarded OR(10,36)

Fork parent 08013d695d73d85b390e5ed783b3954f0c263f65. The map generated at 2026-12-01T11:26:41.773Z lists L-meta-2625 as a conjecture. We checked 168 fork branch heads and the account's open upstream PR list (empty). #7762 and #8170 are merged with ACCEPTED feedback and no outstanding changes. The desk newly issued L-meta-2628 on our status request and confirmed its immediate release with reason other because the requested 2625 remains open. No second assignment was worked and no renewal fell due. The research lemma is not a desk unit or an offered cut. The single-file research branch commit is fc784ca952fbb2dd782b4ae5b9d50f8e31a85ce6.

## Restricted exclusion

Use case 35, the exact prefix printed below up through unguarded OR(10,36), exactly 19 ANDs reading wire 32, ten ordinary ANDs and at most 19 suffix ORs. Starting from the sixth ordinary AND frontier at checkpoint 122 there are 174 independent and 28 dependent products, including 13 shared products. There are 189 distinct products and 99 maximal representatives. Grouped search used four workers and initial group size four, bisecting unsuccessful groups, with a 400-second wall budget. Integer replay on 52 positive and 468 negative rows verified 37 certificates, 24 at suffix OR floor 20 and 13 at floor 21. No weighted solver was needed. An exact finite subcover search (180-second limit) sufficed with 36 of these certificates, omitting line 36. Separate CaDiCaL search with at least 19 guard reads reached its 180-second budget: UNKNOWN. The unrestricted 63-gate question remains open.

## Canonical orientation and conditional floors

PlaneExceptionalPortOrientation works for every finite simple undirected graph and selected set of maximum induced degree one. Color a selected port true exactly when it has a smaller selected neighbor. Adjacent selected ports receive opposite colors, and every true port has exactly one false partner. The Lean statement concerns the graph. The circuit-specific application and integer ranks are checked separately. Pinned Lean 4.36.0, repository checker at 28164b458838a782a295f813b2160036f737cbe7. No changes to the compared verifier, driver, definitions and toolchain paths at upstream a34138142840cd343ecfb9dd9cf66cacee3822a9.

For each of the original 37 donor graphs, compute the maximum exceptional loss at each (number of selected ports, number of induced edges). The edges force two selected ports into a common receiver; a nonedge alone says nothing about their placement. The recurrence branches on omitting the pivot, selecting it isolated, or selecting it with its sole partner and deleting both closed neighborhoods. Independent vertex-ordered enumeration checks the complete table and records the inclusion-minimal sets of forced edges that the charge calculation permits below floor 21. A second end-to-end pass compares the archive byte for byte. Discovery and replay each had a 300-second limit. In 10 pools the zero-forced-pair condition raises floor 20 to 21. Their possible edge alternatives are recorded per certificate, with the following counts (ledger line to number of alternatives): {6: 6, 8: 9, 9: 5, 10: 1, 11: 3, 23: 1, 24: 1, 30: 9, 36: 1, 37: 5}. For instance, on lines 10 and 23 only the edge (27,39) permits a charge below the floor-21 threshold, and on lines 24 and 36 only (11,40) does so. These are necessary conditions on selections in each donor bound, with no assumption that different pools have identical port graphs.

## Stronger integer certificates and successor

For all 24 floor-20 grouped records, seek a stronger bound using maximum-width row packings of size 129, the original size and maximum attainable size (distinct trials, early exit after improvement). The initial 600-second parallel run stopped with BrokenProcessPool after nine reported records. An independent sequential run splitting disconnected residual components and branching on a high-degree vertex had a 360-second limit and timed out (UNKNOWN for unfinished work). For records from line 12 onward a separate sequential pass used a 40-second wall budget per record. Check the individual outcomes below. Only completed, positively replayed certificates enter the strengthened ledger. The two methods may choose different witnesses at equal width. The component method was separately checked at every cardinality on 90 deterministic small graphs against exhaustive subset enumeration. Independently replay the amended and original records and compute the strongest available floor for each product. Five strengthened certificates raise 20 more products to floor 21, increasing the total from 70 to 90 of the same 189 products. The remaining 99 have strongest recorded floor 20. Recompute the successor by adding both ledgers to the parent ranks; previously empty cases remain covered under rank addition.

```text
ACCEPTED (check): PEqualNP.Research.PlaneExceptionalPortOrientation; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2147 constants
PlaneExceptionalPortOrientation 95 verified source hashes
floor histogram [(20, 24), (21, 13)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(10,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
Original record outcomes before worker failure:
line / [rows, width, verified floor] / improved 1 [[129, 2131, 20], [135, 2217, 20]] False
line / [rows, width, verified floor] / improved 2 [[129, 2163, 20], [139, 2310, 20]] False
line / [rows, width, verified floor] / improved 4 [[129, 2192, 20], [140, 2353, 20]] False
line / [rows, width, verified floor] / improved 6 [[129, 2161, 20], [144, 2382, 20]] False
line / [rows, width, verified floor] / improved 7 [[129, 2161, 20], [143, 2366, 20]] False
line / [rows, width, verified floor] / improved 8 [[129, 2168, 20], [143, 2375, 20]] False
line / [rows, width, verified floor] / improved 9 [[129, 2191, 20], [143, 2405, 20]] False
line / [rows, width, verified floor] / improved 10 [[129, 2176, 20], [146, 2430, 20]] False
line / [rows, width, verified floor] / improved 11 [[129, 2157, 20], [144, 2374, 20]] False
Split-component outcomes before the 360-second timeout:
1 [[129, 2131, 20], [135, 2217, 20]] False
2 [[129, 2163, 20], [139, 2310, 20]] False
4 [[129, 2192, 20], [140, 2353, 20]] False
6 [[129, 2161, 20], [144, 2382, 20]] False
7 [[129, 2161, 20], [143, 2366, 20]] False
8 [[129, 2168, 20], [143, 2375, 20]] False
9 [[129, 2191, 20], [143, 2405, 20]] False
10 [[129, 2176, 20], [146, 2430, 20]] False
11 [[129, 2157, 20], [144, 2374, 20]] False
12 [[129, 2175, 20], [139, 2323, 20], [140, 2337, 20]] False
13 [[129, 2147, 20], [141, 2322, 20]] False
15 [[129, 2204, 20], [137, 2324, 20], [138, 2338, 20]] False
16 [[129, 2189, 20], [133, 2247, 20]] False
Split-component outcomes for the remaining records under individual budgets:
12 [[129, 2175, 20], [139, 2323, 20], [140, 2337, 20]] False
13 [[129, 2147, 20], [141, 2322, 20]] False
15 [[129, 2204, 20], [137, 2324, 20], [138, 2338, 20]] False
16 [[129, 2189, 20], [133, 2247, 20]] False
17 [[129, 2166, 20], [137, 2280, 20], [138, 2292, 20]] False
20 [[129, 2168, 20], [137, 2282, 20], [138, 2294, 20]] False
23 [[129, 2214, 20], [144, 2447, 21]] True
24 [[129, 2193, 21]] True
25 [[129, 2173, 20], [130, 2187, 20]] False
26 [[129, 2177, 20], [133, 2236, 20]] False
28 [[129, 2211, 20], [150, 2535, 21]] True
30 [[129, 2197, 20], [146, 2450, 20]] False
34 [[129, 2227, 20], [143, 2436, 20]] False
36 [[129, 2197, 21]] True
37 [[129, 2205, 20], [144, 2435, 21]] True
sizes 174 28 13 189
strengthened 5 products by before/after [((20, 20), 99), ((20, 21), 20), ((21, 21), 70)]
certificate floors zero edges / unrestricted selection [((20, 20), 14), ((21, 20), 10), ((21, 21), 13)]
case35-h19-10-36-mask0-grouped-123.jsonl.gz [(20, 24), (21, 13)]
case35-h19-10-36-mask0-weighted-123.jsonl.gz []
case35-h19-10-36-mask0-strengthened-123.jsonl.gz [(21, 5)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (10, 36, 0) 2650 332381 0 0 0
ranks / sha256 11147 07f07b74c051b7e2469dc4e6d3f3bba3a079b2121df820579eb6ba3689c4ebd3
covered / residual / maximal 1613 972 853
mask / distinct / distinct missing / layouts missing 0 969 794 797
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (10, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332713 166 161 53 213 72 6b83cf3dfc75f053353ed42a85d650a0e64d16617d1cd3aa3aecde7cb003b0dc
survivors with marginal but no common-pool coverage 0
```

## Reproduction

From the research fork root with CADICAL set to the CaDiCaL executable and pinned Lean/Lake on PATH:

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 10 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit123.txt --solver "$CADICAL"

set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-10-36-mask0-postmask-frontier-122.json.gz
h=e3570ad4f3d209fba4fe828206917dd5a74e1d4549cf1bb6e3f73131e195d8ea
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-10-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-123.jsonl.gz" --pair 10 36 --mask 0 >/tmp/disc123
python -u "$p" verify "$f" "$h" "$s-grouped-123.jsonl.gz" --pair 10 36 --mask 0 --output /tmp/left123.gz >/tmp/ver123
h=$(gzip -dc /tmp/left123.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left123.gz "$h" "$s-weighted-123.jsonl.gz" --pair 10 36 --mask 0 >/tmp/wgt123
python -u "$p" verify /tmp/left123.gz "$h" "$s-weighted-123.jsonl.gz" --pair 10 36 --mask 0 --output /tmp/last123.gz >/tmp/end123

set -eu
export OPENBLAS_NUM_THREADS=1
s=research/results/case35-h19-10-36-mask0
f=$s-grouped-123.jsonl.gz
h=$(gzip -dc "$f" | sha256sum | cut -d' ' -f1)
timeout 300 python research/order3_case35_forced_pair_floors.py "$f" "$h" "$s-forced-pairs-123.json.gz"
timeout 300 python research/order3_case35_forced_pair_floors.py "$f" "$h" "$s-forced-pairs-123.json.gz" --replay

set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
s=research/results/case35-h19-10-36-mask0
f=$s-grouped-123.jsonl.gz
h=$(gzip -dc "$f" | sha256sum | cut -d' ' -f1)
lines=$(python -c 'import gzip,json,sys;print(*[i for i,x in enumerate(gzip.open(sys.argv[1]),1) if json.loads(x)[-1]==20])' "$f")
# Reproduce the component-split repacking trials. A completed pass includes all 24 floor-20 records.
python -u research/order3_case35_repack_grouped.py "$f" "$h" "$s-strengthened-123.jsonl.gz" --split-components --lines $lines

set -eu
r=research/results
s=$r/case35-h19-10-36-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-122.json.gz" "8c70d7e0e81fe9ad00bd9b689a1258171830d1a217684146eb697ab94b7f3102" 123 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --skip-empty --ledger "$s-grouped-123.jsonl.gz" --ledger "$s-weighted-123.jsonl.gz" --ledger "$s-strengthened-123.jsonl.gz" >/tmp/aug123

node tools/check-lean.mjs lean/PEqualNP/Research/PlaneExceptionalPortOrientation.lean research/statements/PlaneExceptionalPortOrientation.txt check
```

Uncompressed archive SHA-256:

```text
8c39075a45c9f799dd6fe224964c847e4b08561b4141ea6ba4673e79f582711d  case35-h19-10-36-mask0-forced-pairs-123.json.gz
28cb75a00c7e668abb6a9f84d452e3ae4d61582bdb8c3004f014d0280db77b0f  case35-h19-10-36-mask0-grouped-123.jsonl.gz
0904e6844c8cbd793a2aa41c0af2dca6fcb30595e61c310e735f0daf5735e3d5  case35-h19-10-36-mask0-strengthened-123.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-10-36-mask0-weighted-123.jsonl.gz
6b83cf3dfc75f053353ed42a85d650a0e64d16617d1cd3aa3aecde7cb003b0dc  case35-h19-10-43-mask0-postmask-frontier-123.json.gz
07f07b74c051b7e2469dc4e6d3f3bba3a079b2121df820579eb6ba3689c4ebd3  case35-h19-postmask-ranks-123.json.gz
```
