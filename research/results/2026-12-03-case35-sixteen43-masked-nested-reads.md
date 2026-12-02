# Checkpoint 152 · L-meta-2625 · left-masked OR(16,43)

From fork commit 30297d6b47228c15afa3a8c9ad276f2f65cc7ea5. The [project map](https://data.pequalnp.com/data/map/overview.07b1c43fb547.json) generated 2026-12-02T17:33:31.015Z flags the assignment as conjectural. The desk set it aside with three live reductions and returned no lease for this unit. Checked 197 fork heads and the author's open upstream PRs. #7762 and #8170 are merged with accepted verdicts and no actionable changes.

## Restricted sixth ordinary AND

Case 35, exactly 19 guard-reading ANDs, ten ordinary ANDs, at most 19 suffix ORs. Following AND(3,15) and OR(12,42), fix the third OR column to (wire 16 AND guard wire 32) OR wire 43. Allow the two other variable ORs in independent and dependent configurations. Checkpoint 151 supplies 65 independent products, four dependent products, 65 distinct products and 35 maximal products. Ten grouped certificates cover the entire frontier. A separate signed-column replay gives best supplied floors of 20 for 54 products and 21 for 11. Discovery plus integer replay used a 900-second wall limit and four workers. No weighted MILP certificate was needed. The cumulative census rechecks that the fixed column is empty.

The physical-prefix SAT run appended AND(16,32) then OR(43,45), required at least 19 guard reads and used all 52 positives with seeded negative rows. CaDiCaL had a 180-second search budget. Its actual result is recorded below. This computation and the restricted branch exclusion leave unrestricted 63-gate feasibility unresolved.

## Pair criterion for nested reads

Suppose a wire can be read in any of k+1 modes whose accepted rows are nested by inclusion. A signed target requires the read to accept its true positive rows and to introduce no disallowed negative rows. The Lean theorem proves that one common mode exists for an arbitrary target family exactly when each pair admits a common mode (including a target paired with itself). The least index covering all positive requirements suffices. If it is nonzero, one target fails its positive requirement at the previous index. Pair it with each other target: their common mode must be at least the chosen index, so nestedness transfers every negative constraint to that index. The proof also handles an empty family, a single available mode, and duplicate modes. Nestedness is essential. Take three positive rows, singleton target sets, and three reads accepting respectively the first two, the last two, or the first and last rows. Every pair of targets is covered while the triple is not. Generating the modes or paying for gates is outside this lemma.

The finite audit uses 11 distinct certificate donors, the fixed anchor and all 65 products. For each donor it uses three nested read signatures: donor AND guard AND wire 16, donor AND guard, and raw donor. It compares intersections of per-target index intervals against direct simultaneous reads on every distinct triple. The smaller read is an audit input with no assumption of free circuit realization. Of 503,360 donor/triple incidences, 754 admit a common read and 502,606 fail. Every failing triple already contains an individually infeasible target for that donor. Pair incompatibility contributes zero additional exclusions in this audit.

Lean 4.36.0 and repository checker: ACCEPTED (check): PEqualNP.Research.PlaneNestedReadPairCriterion; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 2151 constants. Checked 95 module hashes against local sources and the upstream definition sources at 11a494dc2d6576f3f0512f8fc0f2ef48b7241cf5. Single-file branch commit f1790e472bfc24ca46e8cfee8c2c6c96e4b58ee9. The verdict applies to the auxiliary theorem and its recorded statement.

## Reproduction

From the research branch in the pinned environment:

```bash
timeout 900 bash -s <<'REPLAY'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-16-43-mask1-postmask-frontier-151.json.gz
h=323c36c77672ee75078a5bc236a3f0cd5683cf3526f18399155603fd0e0f62c8
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-16-43-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-152.jsonl.gz" --pair 16 43 --mask 1 >/tmp/disc152
python -u "$p" verify "$f" "$h" "$s-grouped-152.jsonl.gz" --pair 16 43 --mask 1 --output /tmp/left152.gz >/tmp/ver152
h=$(gzip -dc /tmp/left152.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left152.gz "$h" "$s-weighted-152.jsonl.gz" --pair 16 43 --mask 1 >/tmp/wgt152
python -u "$p" verify /tmp/left152.gz "$h" "$s-weighted-152.jsonl.gz" --pair 16 43 --mask 1 --output /tmp/last152.gz >/tmp/end152

REPLAY
python research/order3_case35_pruning_audit.py research/results/case35-h19-16-43-mask1-postmask-frontier-151.json.gz 323c36c77672ee75078a5bc236a3f0cd5683cf3526f18399155603fd0e0f62c8 research/results/case35-h19-16-43-mask1-grouped-152.jsonl.gz
python research/order3_nested_read_intervals.py research/results/case35-h19-16-43-mask1-postmask-frontier-151.json.gz 323c36c77672ee75078a5bc236a3f0cd5683cf3526f18399155603fd0e0f62c8 research/results/case35-h19-16-43-mask1-grouped-152.jsonl.gz
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneNestedReadPairCriterion.lean research/statements/PlaneNestedReadPairCriterion.txt check
set -eu
r=research/results
s=$r/case35-h19-16-43-mask1
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-151.json.gz" "81853a15fbc93588eff3d4786422336e53ec59807146bb8b635c6321c1199d3c" 152 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --case 16 43 1 --skip-empty --ledger "$s-grouped-152.jsonl.gz" >/tmp/all152


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 16 32 --after-fifteen OR 43 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit152.txt --solver "$CADICAL"

```

## Outcomes and next frontier

```text
group size, passed: [((3, True), 1), ((4, False), 1), ((4, True), 7)]
group size, passed: [((2, True), 2)]
floor histogram [(20, 9), (21, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
banks / source routes 10 450
(hops, final guard bit) / routes [((0, False), 400), ((1, False), 30), ((1, True), 20)]
best supplied floors (0 = unresolved) [(20, 54), (21, 11)]
targets / donors 66 11
donor-triples / feasible / obstructed 503360 754 502606
obstructed despite three individually feasible targets 0
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(16,32) then OR(43,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
fresh (16, 43, 0) 2652 332713 0 0 0
fresh (16, 43, 1) 2651 332287 0 0 0
ranks / sha256 12798 3232500bbb5328dcd1eeaf02de347c738db1496d654e83d63ae42b89515176b6
covered / residual / maximal 1669 916 825
mask / distinct / distinct missing / layouts missing 0 969 752 755
mask / distinct / distinct missing / layouts missing 1 897 191 207
mask / distinct / distinct missing / layouts missing 2 669 156 193
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (16, 44, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2721 344080 295 348 117 431 221 42c10760b7ea26fa87a3d805b68c80b7437b90a20e618b986ba3d11f8069e087
survivors with marginal but no common-pool coverage 0
```
