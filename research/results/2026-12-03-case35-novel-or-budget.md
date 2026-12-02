# Checkpoint 155 · L-meta-2625 · raw OR(18,42)

Parent 309fdbe9240fd3acb52189102fde48eb19a93ea4. The [project map](https://data.pequalnp.com/data/map/overview.15acd4c6f86b.json) generated 2026-12-02T20:23:29.139Z marks the unrestricted finite search conjectural. The desk set the step aside and lists three live reductions and zero open PRs. No lease was taken. Checked 201 fork heads and the account's open upstream PRs. #7762 and #8170 are merged.

## Sixth-position AND case

Use the checkpoint-154 case-35 prefix of seventeen physical gates. In the exactly nineteen guard-read branch of the 63-gate search, the suffix has nineteen ORs and ten ordinary ANDs available. Omitting reads of guard wire 32, fix AND(3,15), OR(12,42), and raw OR(18,42). The next two non-guard operations are ORs with optionally masked inputs, followed by an ordinary AND. The starting archive has 233 independent products, eleven dependent products, 233 distinct and 139 maximal. Verification over the 52 positive and 468 negative rows closes this sixth-AND case. The separate source-route audit gives an OR floor of 20 for 185 products and 21 for 48, both above nineteen. Sixty-five grouped records suffice. The allotted discovery and replay wall time was 900 seconds across four workers. No weighted MILP call was needed.

## A stronger gate-count lemma

PlaneNovelOrBudget counts an OR at a chosen negative row only when its result is false there and its support on the selected positive flags is contained in no earlier wire's false-pivot support. For a bank where each false wire covers at most one flag, a separator of m flags needs at least m−1 counted gates. An earlier covering wire may be unrelated to either operand. During the proof that wire replaces the new output in the tracked set, with no increase in its size. This use of the wire is only for the support count and does not require a functionally equivalent physical rewrite. The theorem permits arbitrary fanout and intervening gates.

The [single-file fork comparison](https://github.com/open-goat/pequalnp-proofs/compare/be3fefff0b9712e4bda884bbf4710425ce7b363f...seankim96:research/l-meta-2625-novel-or-budget) is based on upstream be3fefff0b9712e4bda884bbf4710425ce7b363f, with commit c7d69a898848663756cdca0283199dfb6ea99319. The repository checker and toolchain pin match the upstream files. The manifest hashes below were compared with the checked source and all upstream definition files.

## Fourth and fifth operations

After raw OR(18,42) seventeen ORs remain. Eight negative rows each have an eighteen-flag packing in the available bank, even allowing free copies masked by the guard. Thus every remaining OR must count at every one of these rows. The independent numerical replay checks one maximum packing per tight pivot. Of 2,652 possible fourth OR truth columns, 89 can hit two flags while false at every pivot. For each of these columns, enumerate the fifth OR from the extended bank, with optional masks on both inputs. Requiring at least two flags at both stages leaves 10,749 ordered truth-column pairs. Checking containment in the fourth wire leaves 9,040. Among the 1,709 additional exclusions are 52 distinct independent pairs where the fifth OR has an encoding on two incomparable original operands even though its support is covered by a different earlier wire. For example, after OR(0,3), the result of OR(3,36) is covered at negative row 46. Wires 0 and 36 each hit only flag 16 there, and wire 3 hits only flag 9. Both OR outputs cover exactly flags 9 and 16 on this packing, although their full truth columns differ. These pair counts allow any continuation after the fifth operation. Passing the test gives a necessary condition only.

## Independent bounded search

The physical prefix was fixed through raw OR(18,42), leaving 43 physical gates with at most seventeen ORs. The SAT run enforces novelty on every remaining OR at negative rows 46 and 198 against every earlier wire. For each older wire false at a pivot, some flag must be true on the new OR and false on that older wire. Seed set: 52 positives plus seven negatives. No guard-read condition on the remaining ANDs. Solver wall budget 180 seconds. The result was UNKNOWN, with zero decoded candidates. A separate 15-second-per-query encoding control fixes actual flag and pivot values for the example above: the fourth gate alone is SAT for the novelty clauses and adding the covered fifth gate gives UNSAT. This tests the CNF constraint only. The unrestricted 63-gate question remains open.

## Checks and restart data

```text
ACCEPTED (check): PEqualNP.Research.PlaneNovelOrBudget; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2177 constants
manifest {'rests_on': 1, 'defs': 94}
banks / source routes 65 2925
(hops, final guard bit) / routes [((0, False), 2575), ((1, False), 217), ((1, True), 130), ((2, False), 3)]
best supplied floors (0 = unresolved) [(20, 185), (21, 48)]
tight negative rows [46, 48, 55, 198, 200, 204, 377, 379]
fourth truth columns / eligible 2652 89
ordered pairs after fourth filter / large at both stages / novel at both stages 247110 10749 9040
distinct independent pairs rejected despite incomparable parents 52
example fourth / independent fifth / covering pivot ((0, 3, 0), (3, 36, 0), 46)
fourth choices with surviving fifth 89
OR operands / seconds / verdict / encoded rows / decoded candidates 18 42 180 UNKNOWN 59 0
only fourth OR SAT on fixed gate values
covered independent fifth OR UNSAT on fixed gate values
fresh (16, 44, 1) 2720 343680 0 0 0
fresh (18, 42, 0) 2652 332741 0 0 0
pivot column / products / layouts / row / further OR floor (16, 44, 0) 1 1 198 18
ranks / sha256 13060 8cf7c4fa8829dc2f2042247f73c34e3fc10e63fb15f02f2e5f4fd9fe60ec73b2
covered / residual / maximal 2469 116 111
mask / distinct / distinct missing / layouts missing 0 969 116 116
mask / distinct / distinct missing / layouts missing 1 897 0 0
mask / distinct / distinct missing / layouts missing 2 669 0 0
mask / distinct / distinct missing / layouts missing 3 531 0 0
double-masked maximal representatives 0
next / down-set (19, 42, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2649 332064 4 121 2 122 56 991680a18fc5fd3cd580d49f33a227851fc42c6004aa7697223005627178daa9
survivors with marginal but no common-pool coverage 0
```

From the fork root, with pinned Lean 4.36.0, Python research dependencies and CaDiCaL available:

```bash
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneNovelOrBudget.lean research/statements/PlaneNovelOrBudget.txt check
OPENBLAS_NUM_THREADS=1 python research/order3_case35_novel_or_pairs.py 18 42
OPENBLAS_NUM_THREADS=1 python research/order3_case35_tight_pivot_search.py 18 42 --seconds 180 --novel --solver cadical --witness /tmp/witness155.txt
timeout 900 bash -s <<'LEDGERS'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-18-42-mask0-postmask-frontier-154.json.gz
h=2bc275cff8e66698180061b856e0c651bb28b861573076da69a6f50e986d747e
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-18-42-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-155.jsonl.gz" --pair 18 42 --mask 0 >/tmp/disc155
python -u "$p" verify "$f" "$h" "$s-grouped-155.jsonl.gz" --pair 18 42 --mask 0 --output /tmp/left155.gz >/tmp/ver155
h=$(gzip -dc /tmp/left155.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left155.gz "$h" "$s-weighted-155.jsonl.gz" --pair 18 42 --mask 0 >/tmp/wgt155
python -u "$p" verify /tmp/left155.gz "$h" "$s-weighted-155.jsonl.gz" --pair 18 42 --mask 0 --output /tmp/last155.gz >/tmp/end155
LEDGERS
OPENBLAS_NUM_THREADS=1 python research/order3_case35_pruning_audit.py research/results/case35-h19-18-42-mask0-postmask-frontier-154.json.gz 2bc275cff8e66698180061b856e0c651bb28b861573076da69a6f50e986d747e research/results/case35-h19-18-42-mask0-grouped-155.jsonl.gz
set -eu
r=research/results
s=$r/case35-h19-18-42-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-154.json.gz" "4b0cdf5e3c88ee6e850eb56dbdd540a8da276b46d2f70d9671517cc3a0e8a768" 155 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --case 16 43 1 --case 16 44 1 --case 18 42 0 --prefix-packings lean/PEqualNP/Research/PlaneCase35ThirdOrPacking.lean --pivot "$r/case35-h19-16-44-mask0-pivot-153.json" --skip-empty --ledger "$s-grouped-155.jsonl.gz" >/tmp/pivotall155
```
