# L-meta-2625 · Case 35, first OR rank 8

The [public map](https://data.pequalnp.com/data/map/program/meta_complexity.48f6cf41640a.json) generated December 5, 2026 at 01:28 UTC records the unit as a conjecture. The standard desk returned no free lease for the targeted request. Both existing upstream PRs #7762 and #8170 were merged, and review and inline comment lists were empty. This session resumes fork commit `2737d7546a631fe039f7746fd551c108e08f386b`.

## Formal result

Let each of any number of negative pivots have a packing of n positive rows. For a pair of distinct rows in a packing, their common true input bits are all true at the pivot. Append one fresh column which is the OR of two conjunctions. If any binary monotone circuit on the extended bank separates the packed rows from the pivots using at most n−2 OR gates (formally OR count + 2 ≤ n), each conjunction must miss each pivot and hit exactly one positive row in each associated packing. The two hits must be distinct. Width, number of pivots, packing size and both conjunction masks are variables in the statement.

An unbroken packing forces n ≤ 1 + OR count by pulling the output back through the circuit at the pivot. Hence the new bit must break some pair, taking value one on both rows and zero at the pivot. A conjunction true on two rows contains only factors common to those rows. It would also be true at the pivot, ruling out two hits from one conjunction.

`ACCEPTED (check): PEqualNP.Research.PlaneTightPackingOperandMatching`. The pinned Lean 4.36.0 checker rechecked 2,187 constants using only propext, Quot.sound and Classical.choice. Its proof hash was `41c37fe73383355960d060f527343e0bf27bcd658b3b7029574441553f9ea228`. The manifest matched the file and all 94 definitions modules. The checker, toolchain configuration and definitions tree were identical to upstream `57406018c455f640dae0ad531fb66966ef91359a`. [Checked single file](https://github.com/seankim96/pequalnp-proofs/commit/6926ab8c25bb2c3f82c670c6e55440027d60e2d6). No upstream submission was made because the desk did not offer an eligible reduction. The unrestricted 63-gate claim remains open.

## Concrete case and tests

Fix the Case 35 prefix of 17 gates, 19 guard reads in total, and a suffix with 20 OR gates, 17 guard-reading ANDs and nine ordinary ANDs. The first two OR operands may be guard-masked; later conjunctions and fan-out are free. Full menus refer to truth columns on the ordered 52 positive and 468 negative inputs. First rank 8 is wire 30 OR (wire 19 AND guard wire 32). Second rank 61 is OR(12,42).

The third OR leaves a tail with at most 17 ORs. Two explicit 19-row packings, at negative pivots 46 and 198, impose the formal matching condition. Among 4,753 unordered pairs of 97 canonical conjunctions, the first packing retains 795 pairs and both together retain 543. These pairs produce 538 of the 4,361 third outputs. A search with a limit of 15,000 clique nodes per pivot and 180 seconds overall produced these witnesses; no pivot search returned UNKNOWN. Raw-row replay checks the pairwise packing hypotheses and all operand matches. The 15 outputs surviving the stronger cover screen are among the 538.

The full screen rejected all completions of (8,61). Its 15 retained thirds produced 67,792 fourth candidates. Only paths (61,2717,3932) and (61,3693,2789) required fifths, where all 9,804 choices failed. The independent implementation rebuilt and replayed all 18 nodes of this case within a 360-second wall budget and matched every choice digest and survivor list. Eight existing regression tests passed.

| Pass | Nodes | Candidate outputs | Retained | UNKNOWN |
| --- | ---: | ---: | ---: | ---: |
| thirds | 12 | 51885 | 61 | 0 |
| fourths | 61 | 274052 | 4 | 0 |
| fifths | 4 | 19608 | 0 | 0 |
| rest-thirds | 213 | 893955 | 2067 | 0 |

Each continuation node had a 150-second wall budget. A timeout is UNKNOWN and stays on the frontier. After the first 12 second roots and signed transfers, 213 roots required a third menu. Their pass and the subsequent frontier are saved. 205 second roots and 2067 paths remain. The representative census used a 240-second overall budget. It retained 874 representatives and recorded 1193 dependent paths. A dependent path can close only after its donor closes. The next representative is [369, 2523] after first rank 8.

## Reproduce

```sh
p=research/results
python research/order3_case35_first8_matching.py | cmp - "$p/case35-first8-matching-211.json"
python research/order3_case35_first8_matching.py --replay
python research/order3_case35_continuation_frontier.py "$p/case35-first8-seconds-210.json" "$p/case35-first8-thirds-211.json" "$p/case35-first8-fourths-211.json" "$p/case35-first8-fifths-211.json" | cmp - "$p/case35-first8-frontier-211.json"
python research/order3_case35_continuation_frontier.py "$p/case35-first8-frontier-211.json" "$p/case35-first8-rest-thirds-211.json" | cmp - "$p/case35-first8-final-211.json"
python research/order3_case35_third_representatives.py "$p/case35-first8-final-211.json" | cmp - "$p/case35-first8-reps-211.json"
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneTightPackingOperandMatching.lean research/statements/PlaneTightPackingOperandMatching.txt check
```
