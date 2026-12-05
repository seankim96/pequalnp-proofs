# L-meta-2625 · Case 35, first OR rank 9

Resumed from `98e0967d17ad355dec2110487b83f2a5b818bd52`. At 2026-12-05 03:24 UTC the project map listed the unrestricted 63-gate question as a conjecture. The targeted desk returned no free lease. The account had no open upstream PR. Both #7762 and #8170 were merged, with no outstanding review requests or inline comments. [Public status](https://data.pequalnp.com/data/map/program/meta_complexity.237f8c55c96d.json)

## A minimum ten-negative screen

The physical case has a fixed 17-gate prefix, exactly 19 guard reads overall, and a suffix of 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. Either input of the first two ORs can be guard-masked. Later OR operands may be arbitrary nonempty conjunctions of existing wires, with free fan-out. Full menus use 52 positive and 468 negative rows. First rank 9 is wire 31 OR (wire 19 AND wire 32). At second rank 81, wire 0 OR wire 42, every third OR leaves a tail of at most 17 ORs, so the cover threshold is 18.

The fewest negatives with which this screen rejects the entire third menu at (9,81) is **10**. A sufficient set is [46, 48, 204, 282, 290, 306, 307, 327, 378, 447]. On those negatives, projection of the full candidate menu yields 4,346 distinct outputs. All fail the joint-cover condition. The projection checker regenerates the candidate columns and verifies that they equal the projected full menu.

Of 468 negative rows, only 49 have base cover cost at least 18. Adding a column cannot increase cover cost. Thus all strict single-row obstructions and all tight rows used in a joint test lie among those 49. An exact hitting-set search proposes a suite. When a third output survives, the search grows the suite while preserving that output, then requires all subsequent proposals to meet its complement among the 49 pivots. Ten recorded surviving outputs have pairwise disjoint complements. Any excluding suite has to meet each of them. Thus nine rows always leave an output undetected. A surviving output need not admit a separating tail.

The verifier reconstructs each of these ten outputs by rank, checks its single-row costs on the saved suite, and directly recomputes the joint cover on its tight rows. Enumeration and independent replay each used a 240-second wall budget and terminated successfully.

## Lean result and scope

The theorem `PlaneCase35PivotTransversalNumbers` formalizes the exact hitting numbers of the two concrete families of witness complements. The value for (8,369,2523) is six, with the 23 witnesses from the preceding checkpoint. The value for (9,81) is ten. The first lower bound is a kernel-evaluated branching certificate: choose a row in the first unmet block, discard blocks it hits, and decrease the budget. The second follows by erasing one row per disjoint block. The Lean statement quantifies over arbitrary finite sets of natural row indices and exhibits sets attaining both cardinalities. The replay checks that the literal block lists in the exact Lean statement match the reconstructed certificate complements. Circuit evaluation, candidate completeness and cover computations for these branches are finite computational checks.

Pinned Lean 4.36.0, local repository checker verdict:
```
ACCEPTED (check): PEqualNP.Research.PlaneCase35PivotTransversalNumbers; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2156 constants
manifest 1 94 484ddb95fbce9b54d12670cc2c06306e277d7e9162ed9c38474e454157e744db
```
The source hash and all 94 definition modules matched the checker manifest. The checker entry point, memory helper, Lean verifier and toolchain files matched upstream `3cf98690ff8e121e2b01a7a47ae993b16fd66848`. The formal statement is auxiliary. The desk did not issue an eligible reduction or proof lease. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/3cf98690ff8e121e2b01a7a47ae993b16fd66848...seankim96:research/l-meta-2625-pivot-transversal-numbers)

## Continuations

| Pass | Nodes | Candidate outputs | Retained | UNKNOWN |
| --- | ---: | ---: | ---: | ---: |
| thirds | 16 | 68,340 | 77 | 0 |
| fourths | 77 | 342,160 | 6 | 0 |
| fifths | 6 | 28,328 | 0 | 0 |
| rest-thirds | 208 | 873,386 | 1,970 | 0 |

Each node had a 150-second wall budget with eight workers. A timeout is UNKNOWN and stays open. The first batch covered 16 second roots. Their descendant menus and six signed substitutions reduced the frontier from 230 second roots to 208. For the requested (9,61) path, the raw-row reconstruction independently compared every candidate digest and survivor list within a 360-second budget. The counts at its three levels were [(4361, 15), (67790, 2), (9800, 0)] (outputs, survivors). All eight existing Case 35 tests passed.

The subsequent 208 third menus leave 200 second roots and 1,970 continuation paths. There are 846 representatives and 1,124 conditional substitutions; the latter depend on the donors eventually closing. Resume at full path **(9,464,2514)**. Keep first rank 9 in the global frontier until its own continuations are exhausted. The unrestricted 63-gate question remains open.

## Reproduce

```sh
p=research/results
timeout 240 python research/order3_case35_first9_negative_suite.py | cmp - "$p/case35-first9-negative-suite-213.json"
timeout 240 python research/order3_case35_first9_negative_suite.py --audit "$p/case35-first9-negative-suite-213.json" | cmp - "$p/case35-first9-negative-audit-213.json"
timeout 360 python research/order3_case35_first9_replay.py | cmp - "$p/case35-first9-root61-replay-213.json"
python research/order3_case35_continuation_frontier.py "$p/case35-first9-seconds-212.json" "$p"/case35-first9-{thirds,fourths,fifths}-213.json | cmp - "$p/case35-first9-frontier-213.json"
python research/order3_case35_continuation_frontier.py "$p/case35-first9-frontier-213.json" "$p/case35-first9-rest-thirds-213.json" | cmp - "$p/case35-first9-final-213.json"
python research/order3_case35_third_representatives.py "$p/case35-first9-final-213.json" | cmp - "$p/case35-first9-reps-213.json"
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35PivotTransversalNumbers.lean research/statements/PlaneCase35PivotTransversalNumbers.txt check
```
