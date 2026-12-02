# Checkpoint 157 · Case 35 · raw OR(21,42)

Parent db866bb861fdaab160edb5a996b803038be8fdab. The [project map](https://data.pequalnp.com/data/map/overview.c40a75bdca11.json) generated 2026-12-02T22:25:24.992Z still records L-meta-2625 as conjectural. Its desk row has three live reductions, zero open PRs and step status set_aside. No lease acquired. The seankim96 account has no open upstream PRs. #7762 and #8170 are merged with accepted checks and no actionable comments. Reviewed 203 prepared fork heads.

## Sixth ordinary operation is AND

Fix the seventeen physical gates of case 35 and nineteen guard reads in the 63-gate budget. The suffix has ten ordinary ANDs and nineteen ORs. Ignoring guard reads, take AND(3,15), OR(12,42), raw OR(21,42), two variable ORs with optionally masked inputs and then an ordinary AND. The starting frontier has 299 distinct independent products (154 maximal), no dependent products. Its uncompressed SHA-256 is 522db6a7fa45d43dcc27ffac0c8f88f13e3f6d4a0113d29d0bbcc595392350e3.

Grouped discovery and weighted fallback ran with four workers under a 900-second wall limit. Eighty grouped records eliminated 298 products. The last product required one weighted certificate. HiGHS had twelve seconds per MILP call. All four calls returned status zero. Integer certificate replay used the full 52 positive and 468 negative inputs. A separate source-route audit checked 3,645 routes and recovered a minimum of 20 ORs on 262 products and 21 on 37. Each exceeds the available nineteen. This closes the stated sixth-AND case.

## A path criterion for charging ORs

The single-file theorem PlaneConnectedOrBudget generalizes checkpoint 156. For m flags at a negative pivot, join two flags whenever an earlier pivot-false wire accepts both. An OR whose parents' supports contain flags in the same connected component can be skipped when counting necessary ORs. With initially singleton or empty supports and a separating output, at least m−1 remaining ORs must be charged. This remains valid with arbitrary intervening ANDs and wire reuse. The proof propagates monochromaticity along the reflexive-transitive closure of the earlier edges. It does not require one earlier wire to witness the entire path. [Checked one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/f03ead077db566cbb824a276f98fed00014ba2ec...seankim96:research/l-meta-2625-connected-or-budget), commit 8705c8e5c83d96c0056d4af965e9879f0491143f. Matched the checker, toolchain and definition-source hashes to that upstream revision.

In a separate family after the same third OR, take four subsequent ordinary ORs (a,b), (b,c), (c,d), (a,d) on unmasked older bank wires. Require all four older wires to be false and to carry four distinct singleton flags at each of the ten tight pivots. Enumerating the ordered physical choices excluded 9,744 layouts. At a tight pivot, the three path edges connect the endpoints before the closing OR. No single earlier wire connects both endpoints. As an independent finite check, after the four ORs retain one endpoint flag and the fourteen outside the component. Replay against all physical wires and free guard masks leaves fifteen separated flags requiring fourteen future ORs, with just thirteen available. The count refers to this four-cycle family alone.

## Physical SAT search

CaDiCaL had a separate 120-second budget. Fixed the twenty-gate prefix through raw OR(21,42); allowed 43 further gates with at most seventeen ORs. Required OR novelty on tight negative rows 46 and 198, with no further guard-read-count restriction. Initial encoding: 52 positive and seven negative rows. No decoded candidate; timeout UNKNOWN. No unrestricted 63-gate conclusion.

## Checks and next frontier

```text
ACCEPTED (check): PEqualNP.Research.PlaneConnectedOrBudget; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2180 constants
manifest {'rests_on': 1, 'defs': 94}
floor histogram [(20, 61), (21, 19)]
independent, dependent, union, maximal 1 0 1 1 7e4ebdd82a803185d6b8776e97e1c58d4a113b2c65a5a86a85a26d439914ff67
0x37fe70000000000000000000000003f7ff3c7f9e00000000000000000c200224080000 MILP statuses [(129, -8, 0), (129, 0, 0), (129, 4, 0), (97, -14, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
banks / source routes 81 3645
(hops, final guard bit) / routes [((0, False), 3209), ((1, False), 267), ((1, True), 162), ((2, False), 7)]
best supplied floors (0 = unresolved) [(20, 262), (21, 37)]
tight rows [46, 48, 104, 106, 198, 200, 213, 224, 377, 379]
eligible raw wires / ordered four-cycle layouts excluded 12 9744
example indices / negative row / fifteen retained flags ((0, 4, 5, 8), 46, [1, 4, 8, 9, 11, 14, 16, 19, 20, 25, 31, 37, 41, 44, 51])
OR operands / seconds / verdict / encoded rows / decoded candidates 21 42 120 UNKNOWN 59 0
fresh (19, 42, 0) 2649 332064 0 0 0
fresh (21, 42, 0) 2652 332737 0 0 0
pivot column / products / layouts / row / further OR floor (16, 44, 0) 1 1 198 18
ranks / sha256 13163 8d6cf97571421d5e3156dda8822a5fe972ab6ca3a7865cae0b889fb438a3e7fa
covered / residual / maximal 2473 112 109
mask / distinct / distinct missing / layouts missing 0 969 112 112
mask / distinct / distinct missing / layouts missing 1 897 0 0
mask / distinct / distinct missing / layouts missing 2 669 0 0
mask / distinct / distinct missing / layouts missing 3 531 0 0
double-masked maximal representatives 0
next / down-set (22, 42, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332737 15 356 10 358 171 abf645f1877c8c332fd6293be9628a2ce7c417366d2cf7bb15ce45430e6b44ce
survivors with marginal but no common-pool coverage 0
```

From the fork root with the repository's pinned Lean 4.36.0 environment, CaDiCaL and Python dependencies:

```bash
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneConnectedOrBudget.lean research/statements/PlaneConnectedOrBudget.txt check
OPENBLAS_NUM_THREADS=1 python research/order3_case35_four_cycle.py 21 42
OPENBLAS_NUM_THREADS=1 python research/order3_case35_tight_pivot_search.py 21 42 --seconds 120 --novel --solver cadical --witness /tmp/witness157.txt
timeout 900 bash -s <<'LEDGERS'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-21-42-mask0-postmask-frontier-156.json.gz
h=522db6a7fa45d43dcc27ffac0c8f88f13e3f6d4a0113d29d0bbcc595392350e3
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-21-42-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-157.jsonl.gz" --pair 21 42 --mask 0 >/tmp/disc157
python -u "$p" verify "$f" "$h" "$s-grouped-157.jsonl.gz" --pair 21 42 --mask 0 --output /tmp/left157.gz >/tmp/ver157
h=$(gzip -dc /tmp/left157.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left157.gz "$h" "$s-weighted-157.jsonl.gz" --pair 21 42 --mask 0 >/tmp/wgt157
python -u "$p" verify /tmp/left157.gz "$h" "$s-weighted-157.jsonl.gz" --pair 21 42 --mask 0 --output /tmp/last157.gz >/tmp/end157
LEDGERS
OPENBLAS_NUM_THREADS=1 python research/order3_case35_pruning_audit.py research/results/case35-h19-21-42-mask0-postmask-frontier-156.json.gz 522db6a7fa45d43dcc27ffac0c8f88f13e3f6d4a0113d29d0bbcc595392350e3 research/results/case35-h19-21-42-mask0-{grouped,weighted}-157.jsonl.gz
set -eu
r=research/results
s=$r/case35-h19-21-42-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-156.json.gz" "62c151ec7035bcb982045208833db0c30015cb31e67abc11e4aee8644272f236" 157 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --case 16 43 1 --case 16 44 1 --case 18 42 0 --case 19 42 0 --case 21 42 0 --prefix-packings lean/PEqualNP/Research/PlaneCase35ThirdOrPacking.lean --pivot "$r/case35-h19-16-44-mask0-pivot-153.json" --skip-empty --ledger "$s-grouped-157.jsonl.gz" --ledger "$s-weighted-157.jsonl.gz" >/tmp/pivotall157
```
