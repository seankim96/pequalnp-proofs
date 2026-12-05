# L-meta-2625 · Case 35, first OR rank 10

Resumed research commit `c24e12fd43a9d86291df0ecadd04e035b037db58`. The [project map](https://data.pequalnp.com/data/map/program/meta_complexity.c6e3f7b42030.json) generated on 2026-12-05 at 06:44 UTC listed the unrestricted 63-gate question as a conjecture. The desk issued no lease and last reported the unit unavailable to this handle (not open). Both upstream PRs [7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were merged with ACCEPTED checker comments and no review changes. This checkpoint is fork research.

## Certified subtree (10,82)

Fix the 17-gate prefix and require 19 guard reads in the whole circuit. The suffix allocation is 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. On all 52 positive and 468 negative tests, the first OR output is wire 36 OR (wire 19 AND wire 32). The second is wire 0 OR wire 12. The next OR may join two arbitrary nonempty conjunctions of the current wires, which may be reused.

| OR | Canonical words | Retained ranks | Evasion CNF (variables, clauses) | Verdict |
| --- | ---: | --- | --- | --- |
| Third | 4,287 | 2639 | 6,027 / 58,259 | UNSAT, LRAT verified |
| Fourth after 2639 | 4,367 | none | 6,012 / 59,092 | UNSAT, LRAT verified |

For each legal OR output the evasion query requires it to escape all certified packing exclusions and all signed dominations by retained words. The positive control fixed the third output to rank 2639 with the domination exclusion removed. CaDiCaL returned SAT and every clause was checked against its model. The fourth menu closes all completions of the retained third output under this suffix allocation. The concrete circuit-to-CNF argument uses the research encoder. The LRAT check certifies the resulting formulas.

The two menus used 22 single-pivot and 66 two-pivot certificates in total. The enumeration budget was 150 seconds per node, packing used 10,000 search nodes per clique, CaDiCaL used 120 seconds per query and the pinned Lean Std LRAT checker used 90 seconds per proof. Neither evasion query nor the control timed out. The JSONL ledger records every packing and the CNF and LRAT hashes. A second replay reproduced it byte for byte.

## Remaining first-rank-10 menus

A canonical cover census expanded the 902 pending fourth-OR representatives and their retained children. Each batch used eight workers and 150 seconds per node. The table counts candidates separately at each node. The two LRAT checks above cover the indicated subtree. The other branches use the enumerator and signed dominance transfers. One node in each of the 19 batch files was replayed against both the candidate and exclusion hashes.

| Stage | Nodes | Canonical words examined | Retained | UNKNOWN |
| --- | ---: | ---: | ---: | ---: |
| fourths | 902 | 3,897,558 | 185 | 0 |
| fifths | 185 | 834,471 | 0 | 0 |

The reconstructed frontier has zero open continuations under first OR rank 10. Applying signed dominance to the first-OR menu closes ranks 10, 247, 865, 895, 1233, 1254. The 20-OR suffix still has 1,117 open first ranks (958 representatives). For first rank 12 the second menu has 2,515 words, 230 retained ranks and 209 representatives. Resume the third OR at **(12,61)**.

## Lean signature multiplicity bound

Let a monotone fan-in-two circuit with at most k OR gates separate the specified rows. Each of the distinct negative pivots has a positive packing of size k+1−s (natural subtraction). Assume every selection of B+1 pivots admits a joint packing of size k+2. Then the number of pivots is at most B times the sum of k choose i over 0 ≤ i ≤ s. For B=2 this uses triple packings and allows two pivots to share a signature.

Singleton packings force each padded OR signature into the radius-s Hamming ball around the all-false vector. If a signature occurs more than B times, take B+1 members of its fiber. Their joint packing would need k+2 terms after pulling through the OR gates, while the shared signature allows at most k+1 terms. Counting the fibers proves the bound. Applying this criterion to the unrestricted circuit problem still requires suitable pivot and packing witnesses.

```
manifest 1 94 d70d3063d275ea8f30618c0d446a2e13d0d06848613f9675e0a27a4d3623f55a
ACCEPTED (check): PEqualNP.Research.PlanePivotBallMultiplicity; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2203 constants
```

The verifier, toolchain, definitions and checker entry points were matched to upstream `cf604a7cf56e714d57926c2d0c25bc82d5e3c30d`. The eight Case 35 regression tests passed. The pinned Lean check also accepted the three-bit majority example. The three weight-two rows require at least two OR gates to separate them from the three singleton rows. No two singleton pivots witness a packing of three positives, but all three pivots together do. [Single-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/cf604a7cf56e714d57926c2d0c25bc82d5e3c30d...seankim96:research/l-meta-2625-pivot-ball-multiplicity)

## Replay

```bash
python research/order3_case35_first10_certify.py --second-rank 82 > /tmp/first10-r82.jsonl
cmp /tmp/first10-r82.jsonl research/results/case35-first10-r82-proofs-216.jsonl
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlanePivotBallMultiplicity.lean research/statements/PlanePivotBallMultiplicity.txt check
(cd lean && lake env lean ../research/CheckPlanePivotMultiplicityExample.lean)
p=research/results
stages=()
for level in fourths fifths sixths sevenths eighths ninths; do
  for f in "$p"/case35-first10-"$level"-*-216.json; do
    if test -f "$f"; then stages+=("$f"); fi
  done
done
python research/order3_case35_continuation_frontier.py "$p/case35-first10-final-215.json" "${stages[@]}" "$p/case35-first10-reps-215.json" | cmp - "$p/case35-first10-final-216.json"
```
