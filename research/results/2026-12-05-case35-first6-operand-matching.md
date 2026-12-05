# L-meta-2625 · Case 35, first OR rank 6 and fourth-operand matching

The previous fork checkpoint is `8a4c1605e095390f9bc5a961f623748f6ff2cccd`. The [project map](https://data.pequalnp.com/data/map/program/meta_complexity.29c717656670.json) generated at 00:23 UTC on December 5, 2026 lists L-meta-2625 as a conjecture. The targeted standard desk returned no lease. The account had no open upstream PRs. Both #7762 and #8170 were merged with no outstanding change requests.

## Assumptions

Fix the 17-gate Case 35 prefix and 19 total guard reads. The suffix allocation is 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. Either input of either of the first two ORs may be masked by the guard. Later OR inputs may be any nonempty conjunction of earlier wires with unrestricted fan-out. The relaxations allow more conjunctions than the physical budget. The first OR is OR(31,36), rank 6. Ranks refer to sorted canonical truth columns in the local bank. The full screen uses 52 positive and 468 negative inputs. All quoted negative indices start at zero within the negative rows.

## Fourth-operand matching

At full-menu ranks (6,180,2642) the second OR is OR(2,8) and the third OR is OR(13,42). The Lean theorem quantifies over arbitrary conjunction masks for the fourth OR. Assume a binary monotone tail with at most 16 ORs accepts the 52 extended positives and rejects the two extended negative pivots 198 and 48. In each of seven specified 18-positive packings, both operands miss the associated pivot, each operand accepts exactly one packed row, and their hits are distinct.

If the new bit fails to separate an intersection of two packed positives from the pivot, the 18-row obstruction persists on the extended bank, forcing at least 17 residual OR gates. Once the new bit separates a pair, it is false at the pivot. A conjunction that hits two packed positives necessarily hits their common bits and hence the pivot. Thus each operand can hit at most one packed positive, and the separated pair forces two distinct hits.

Pinned Lean 4.36.0 and the repository checker returned `ACCEPTED (check): PEqualNP.Research.PlaneCase35FourthOperandMatching; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2188 constants`. Proof SHA-256 `b8ddaf44fbf19eece98cb2bae5db8cfa2e41e8ff270a2d936841e1093c992eaf`. The proof source and all 94 definition modules matched the checker manifest. The pinned configuration, checker and entire definitions tree matched upstream `01823c673dbdd1e16e76e46744c28ae9a22bd04d`. [One-file contribution](https://github.com/seankim96/pequalnp-proofs/commit/7ad0cbfcd1ab98531c61294cc39a9501b2e0a6d8). The official checker ran in `check` mode on the recorded supporting statement. The assignment has no eligible reduction lease. An intermediate seven-packing verifier process exited 137 without a verdict. The final proof checks the pairwise conditions separately for each packing.

## Finite replay and negative-row reduction

The full menus have 4,288 third choices and 4,367 fourth choices on the sole surviving third. There are 97 canonical conjunctions and 4,753 unordered operand pairs with repetition. The seven packing tests retain respectively 679, 364, 293, 270, 248, 227 and 207 distinct fourth outputs. Across the complete fourth menu 4,162 choices fail a single-pivot cover and 205 fail the joint cover. Among the 207 passing the seven packing tests, two fail the single-pivot test and 205 fail the joint test.

With just the five negatives 48, 198, 252, 291 and 310, the fourth menu has 4,360 distinct projected outputs. Exactly 4,155 fail a single-pivot cover and 205 fail a joint cover; none remain. Removing any one of these five leaves an explicit output undetected by this screen. These deletion witnesses say nothing about realizability.

A different suite using negatives 48, 198, 263, 293, 307 and 379 suffices for the entire second-rank-180 branch. Rebuilding the menu on those 58 total rows gives 4,278 third outputs. Exactly one survives, at projected rank 1,377, equal to the projection of full rank 2,642. All 4,357 projected fourth outputs then fail (4,152 single, 205 joint). This enumeration is an independently reproducible computation. The seven-packing necessity statement above is kernel-checked.

## First rank 6

| Next OR | Nodes | Candidate edges | Retained | UNKNOWN |
| --- | ---: | ---: | ---: | ---: |
| fourths | 846 | 3655405 | 161 | 0 |
| fifths | 161 | 729442 | 0 | 0 |

These records cover all 846 representative continuations left by the preceding run. The assembler verified 1,186 signed substitutions against all 520 rows before closing the dependent paths. All 2,511 second choices under first rank 6 are now computationally excluded, including the ones closed in earlier runs. Each continuation had a 150-second limit. Packing construction capped each initial clique search at 15,000 nodes and each refinement at 20,000 nodes. All recorded continuation nodes finished. A separate 240-second-budget raw-row replay completed for rank 180, including both restricted negative suites. Eight existing Case 35 regression tests passed. One supplementary multi-node replay process was killed with exit 137. The bounded project classifier subsequently replayed one node from each recorded continuation shard, including the exclusion digest.

## Resume

The global first menu contains 2,449 columns. This closure resolves ranks [6, 246]; 1,129 first ranks remain, represented by 961 sufficient ranks with 168 conditional transfers. Next first rank 8 represents wire 30 OR (wire 19 AND guard wire 32). Its second menu has 2,510 choices. 230 remain after screening, with 209 sufficient representatives and 21 signed transfers. Start at full-menu path (8,61). The unrestricted 63-gate question remains open.

```sh
p=research/results
python research/order3_case35_first6_r180_matching.py
python research/order3_case35_continuation_frontier.py "$p/case35-first6-final-209.json" "$p"/case35-first6-fourths-*-210.json "$p"/case35-first6-fifths-*-210.json "$p/case35-first6-representatives-209.json" | cmp - "$p/case35-first6-final-210.json"
python research/order3_case35_completed_first.py "$p/case35-twenty-or-first-frontier-208.json" "$p/case35-first6-final-210.json" | cmp - "$p/case35-twenty-or-first-frontier-210.json"
PYTHONPATH=research python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35FourthOperandMatching.lean research/statements/PlaneCase35FourthOperandMatching.txt check
```
