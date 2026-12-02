# Checkpoint 156 · L-meta-2625 · OR(19,42) and overlapping flag supports

Parent 1c89a2393aee6a94e4cca6961d430b04125bd30c. The [project map](https://data.pequalnp.com/data/map/overview.6882097be9ea.json) generated 2026-12-02T21:28:33.347Z lists this finite search as conjectural. The desk reports set_aside, three live reductions, and zero open unit PRs. No lease was taken. Checked 202 fork heads and the account's open upstream PRs. The discussions of #7762 and #8170 both end with an accepted checker result and both PRs are merged.

## Sixth-position AND

In case 35 fix the first seventeen physical gates, the nineteen-guard-read branch of the 63-gate budget, and its ten ordinary ANDs and nineteen ORs in the suffix. Index suffix operations with guard reads omitted. Fix AND(3,15), OR(12,42), raw OR(19,42), two variable ORs with optionally masked operands, then an ordinary AND. The previous census left 121 independent and two dependent products, 122 distinct and 56 maximal. Four workers received a 900-second total discovery and verification budget. Twenty-two grouped certificates sufficed and no weighted solver invocation was needed. Replay on the 52 positive and 468 negative inputs excludes all 122 products. The independent audit traces 990 routes and gives lower bounds of twenty ORs on 98 products and twenty-one ORs on 24; the budget is nineteen.

## Lean theorem

PlaneBridgeOrBudget concerns a list of fan-in-two AND/OR gates with arbitrary wire reuse. Fix one negative pivot and m positive flags. The support of a wire true at the pivot is empty. Otherwise its support is the flags where it is true. Assume each starting wire has support of size at most one. A separating output needs at least m−1 ORs that are false at the pivot and whose two parents' supports are not both intersected by any single older support.

Start with a different color on each flag. Maintain one color per nonempty wire support. An AND's support lies in a single parent's support. When an earlier wire meets both OR parents' supports, their colors already agree. The same coloring thus works after that OR. In the remaining false-OR case, identify the two parent colors. This loses at most one color and preserves every older monochromatic support. Since the separating output covers all flags in one color, at least m−1 charged gates must have occurred. This works even when the bridging wire feeds neither operand and the two operand supports are disjoint.

Pinned Lean 4.36.0, repository checker in check mode. Verified the theorem source hash and the definition-source manifest against upstream 29d756ef80432ef129dae0b1991c269ed91a6298. [Single-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/29d756ef80432ef129dae0b1991c269ed91a6298...seankim96:research/l-meta-2625-bridge-or-budget), commit a5cb920bb10ff0b2e5cadcfac7baacc59102c0d9.

## Sixth-position OR

In a different branch the fourth, fifth and sixth operations are ORs. After raw OR(19,42), seventeen ORs remain. Seven negative rows admit packings of eighteen flags, so all seventeen ORs must be charged at each of these pivots. Among 2,649 fourth truth columns, 77 pass the first packing filter. For each fourth/fifth pair (y,z) surviving the novelty filters, enumerate every sixth OR from earlier wires or their guard masks, including y and z and their masks. Count ordered triples of truth columns rather than physical operand encodings.

The checkpoint-155 novelty test leaves 637,450 triples. At one pivot, if y and z share a flag, a hypothetical OR(y,z) costs zero in the new theorem since y itself meets both operands. A subsequent OR whose output support is inside that union and whose two operands have nonempty support also costs zero. The novelty filter ensures both operands contribute. Inserting the auxiliary OR before the sixth gate preserves the physical computation by reindexing its suffix; it uses no charged gate at this pivot. This excludes another 4,840 triples. We also verified each exclusion independently: retain one flag of this union and all flags outside it. On the actual bank after six operations, including free guard copies, at least sixteen flags still form a packing. They require at least fifteen later ORs but only fourteen remain. The 632,610 survivors pass these tests and have no asserted realizability verdict.

As a direct application without an auxiliary gate, restrict the fifth OR to an independent layout and the sixth OR to OR(y,k) with k an unmasked earlier bank wire. Among 62,480 novel layouts, 2,090 have an actual older wire z intersecting both disjoint parents at a tight pivot. This is a count of layouts within the restricted family, not an additional number to add to 4,840. For example on negative row 41, y=OR(3,4) covers flags 6 and 9 and wire 5 covers flag 10. Independent z=OR(3,5) covers flags 9 and 10. The sixth OR(y,5) has support not contained in any one older wire but cannot decrease the number of colors.

## Independent physical search

CaDiCaL ran for 180 seconds on the fixed physical prefix through raw OR(19,42), with 43 further gates, at most seventeen ORs, and the older-wire novelty constraints on negative rows 46 and 198. The guard-read count of the remaining gates was unrestricted. The initial 59 rows were all 52 positives and seven negatives. The verdict was UNKNOWN with zero decoded circuits. The overall 63-gate question remains open.

## Checks and next frontier

```text
ACCEPTED (check): PEqualNP.Research.PlaneBridgeOrBudget; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2180 constants
manifest {'rests_on': 1, 'defs': 94}
banks / source routes 22 990
(hops, final guard bit) / routes [((0, False), 868), ((1, False), 77), ((1, True), 44), ((2, False), 1)]
best supplied floors (0 = unresolved) [(20, 98), (21, 24)]
tight negative rows [41, 46, 48, 198, 200, 377, 379]
fourth truth columns / eligible 2649 77
ordered pairs after fourth filter / large at both stages / novel at both stages 212882 8104 6655
distinct independent pairs rejected despite incomparable parents 22
example fourth / independent fifth / covering pivot ((3, 13, 0), (3, 30, 0), 41)
fourth choices with surviving fifth 77
all sixth OR truth-column triples large / novel / virtual-bridge exclusions / remaining 894867 637450 4840 632610
sixth OR(y,older) novel layouts / bridged / remaining 62480 2090 60390
bridge example fourth / independent fifth / sixth partner / negative row ((3, 4, 0), (3, 5, 0), 5, 41)
flags [0, 4, 5, 6, 7, 9, 10, 11, 14, 16, 22, 29, 30, 34, 37, 40, 47, 48]
wire 5 pivot 0 support [10]
fourth pivot 0 support [6, 9]
fifth pivot 0 support [9, 10]
sixth pivot 0 support [6, 9, 10]
OR operands / seconds / verdict / encoded rows / decoded candidates 19 42 180 UNKNOWN 59 0
fresh (18, 42, 0) 2652 332741 0 0 0
fresh (19, 42, 0) 2649 332064 0 0 0
pivot column / products / layouts / row / further OR floor (16, 44, 0) 1 1 198 18
ranks / sha256 13082 62c151ec7035bcb982045208833db0c30015cb31e67abc11e4aee8644272f236
covered / residual / maximal 2471 114 110
mask / distinct / distinct missing / layouts missing 0 969 114 114
mask / distinct / distinct missing / layouts missing 1 897 0 0
mask / distinct / distinct missing / layouts missing 2 669 0 0
mask / distinct / distinct missing / layouts missing 3 531 0 0
double-masked maximal representatives 0
next / down-set (21, 42, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332737 0 299 0 299 154 522db6a7fa45d43dcc27ffac0c8f88f13e3f6d4a0113d29d0bbcc595392350e3
survivors with marginal but no common-pool coverage 0
```

From the fork root with the pinned Lean release, Python research dependencies and CaDiCaL available:

```bash
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneBridgeOrBudget.lean research/statements/PlaneBridgeOrBudget.txt check
OPENBLAS_NUM_THREADS=1 python research/order3_case35_novel_or_pairs.py 19 42 --sixth-bridge
OPENBLAS_NUM_THREADS=1 python research/order3_case35_tight_pivot_search.py 19 42 --seconds 180 --novel --solver cadical --witness /tmp/witness156.txt
timeout 900 bash -s <<'LEDGERS'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-42-mask0-postmask-frontier-155.json.gz
h=991680a18fc5fd3cd580d49f33a227851fc42c6004aa7697223005627178daa9
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-42-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-156.jsonl.gz" --pair 19 42 --mask 0 >/tmp/disc156
python -u "$p" verify "$f" "$h" "$s-grouped-156.jsonl.gz" --pair 19 42 --mask 0 --output /tmp/left156.gz >/tmp/ver156
h=$(gzip -dc /tmp/left156.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left156.gz "$h" "$s-weighted-156.jsonl.gz" --pair 19 42 --mask 0 >/tmp/wgt156
python -u "$p" verify /tmp/left156.gz "$h" "$s-weighted-156.jsonl.gz" --pair 19 42 --mask 0 --output /tmp/last156.gz >/tmp/end156
LEDGERS
OPENBLAS_NUM_THREADS=1 python research/order3_case35_pruning_audit.py research/results/case35-h19-19-42-mask0-postmask-frontier-155.json.gz 991680a18fc5fd3cd580d49f33a227851fc42c6004aa7697223005627178daa9 research/results/case35-h19-19-42-mask0-grouped-156.jsonl.gz
set -eu
r=research/results
s=$r/case35-h19-19-42-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-155.json.gz" "8cf7c4fa8829dc2f2042247f73c34e3fc10e63fb15f02f2e5f4fd9fe60ec73b2" 156 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --case 16 43 1 --case 16 44 1 --case 18 42 0 --case 19 42 0 --prefix-packings lean/PEqualNP/Research/PlaneCase35ThirdOrPacking.lean --pivot "$r/case35-h19-16-44-mask0-pivot-153.json" --skip-empty --ledger "$s-grouped-156.jsonl.gz" >/tmp/pivotall156
```
