# L-meta-2625 · Case 35, first two OR ranks (10,61)

Parent `52e3713a360e56adb1e541728a96528238a146e5`. The 2026-12-05 [project map](https://data.pequalnp.com/data/map/program/meta_complexity.c44d5fed1938.json) listed 2625 as a conjecture. The targeted desk returned no free lease. Both #7762 and #8170 were merged and had ACCEPTED comments with no review or inline change requests. No upstream PR was open for seankim96.

## Circuit family and exclusion

Fix the Case 35 prefix of 17 gates, with 19 guard reads overall. The suffix allocation is 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. The first two OR inputs can be guard masked. The selected outputs are wire 36 OR (wire 19 AND wire 32), then wire 12 OR wire 42. The raw bank and these ranks were checked on all 52 positive and 468 negative rows. Each later OR may join arbitrary nonempty conjunctions of the current wires with unrestricted reuse.

| Next OR | Nodes | Canonical candidate outputs | Retained |
| --- | ---: | ---: | ---: |
| Third | 1 | 4,361 | 15 |
| Fourth | 15 | 67,797 | 2 |
| Fifth | 2 | 9,806 | 0 |

The surviving fourth paths ended in (2718,3933) and (3693,2790). Both fifth menus closed. The direct cover census used a 150-second budget per node, eight workers, and recorded no UNKNOWN nodes. The signed substitution from second rank 61 also removed second rank 396.

For each of the 18 nodes, an independent evasion formula encoded arbitrary nonempty subsets of the wire bank as the two conjunction operands. It required every packing certificate to fail and excluded outputs dominated by any retained candidate. A dominating replacement accepts at least the same positive rows and at most the same negative rows, so a monotone tail preserves separation after substitution. The packing test used 198 single-pivot and 540 two-pivot certificates. At a stage with t OR gates left, a single packing of size t+2 suffices; in the paired test each pivot has a packing of size t+1 and the pair has a packing of size t+2. These counts follow from signature capacity for monotone binary circuits.

CaDiCaL 2.1.2 returned UNSAT on all 18 evasion queries. The Lean 4.36.0 Std LRAT checker accepted every certificate. All 17 retained outputs also had individual SAT controls with the domination exclusions removed. Each model satisfied every generated clause. Thus the UNSAT results at the first two stages do not rely on the retained outputs themselves being impossible at that stage. The final two nodes have empty survivor lists. The packing search had a 10,000-node limit per clique. The SAT budget was 120 seconds per query, and the LRAT replay budget was 90 seconds per proof. No timeout occurred. The JSONL ledger records every packing, the exact row indices, transitions, formula and proof hashes, and controls. The translation of the circuit family into these CNFs is a separate computational argument.

## General Lean lower-bound criterion

Let a monotone binary circuit with at most k OR gates separate the positive and negative rows. Suppose each of a list of distinct negative pivots admits a positive packing of size k+1−s (natural subtraction), and each pair admits a joint packing of size k+2. Then the number of pivots is at most the Hamming-ball volume, the sum of k choose i over i from 0 through s. In particular, a larger such family rules out any separator with at most k OR gates. This version allows arbitrary slack s, including zero and s greater than k.

The proof pads each pivot’s OR-output signature to length k with false bits. The singleton packing bounds the number of true bits by s. The pair packing makes the padded signatures distinct. A layer of length-k bit strings with exactly i true bits has k choose i elements. The theorem applies to any input width and finite list of pivots meeting the stated conditions. The unrestricted 63-gate question remains open.

Repository checker and manifest:
```
manifest 1 94 fbf824828ff67272fabc76c06a0e164954b3ce21c6f3d211874e8e9289fc6ab3
ACCEPTED (check): PEqualNP.Research.PlanePivotHammingBallBound; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2202 constants
```
The exact theorem source, all 94 definition modules, toolchain, checker entry point and verifier were matched against the pinned environment and upstream `e0891ae45c6f4df22cb3e73914c7b567e8040fa0`. Eight existing Case 35 regression tests passed. The three earlier rank-464 CNF hashes were reproduced after factoring out the common encoder. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/e0891ae45c6f4df22cb3e73914c7b567e8040fa0...seankim96:research/l-meta-2625-pivot-hamming-ball)

## Handoff

With first rank 10 fixed, a further 228 third menus evaluated 958,495 candidates, retaining 2,220 before transfer. UNKNOWN count: 0. Frontier reconstruction leaves 216 second ranks, 2,220 continuation paths and 902 representatives. The global first-rank frontier still includes 10. Resume the fourth OR at **(10,82,2639)**.

## Reproduce

Run from the research checkout with the pinned toolchain executables on PATH.

```sh
python research/order3_case35_first10_certify.py > /tmp/case35-first10-replay.jsonl
cmp /tmp/case35-first10-replay.jsonl research/results/case35-first10-r61-proofs-215.jsonl
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlanePivotHammingBallBound.lean research/statements/PlanePivotHammingBallBound.txt check
```
