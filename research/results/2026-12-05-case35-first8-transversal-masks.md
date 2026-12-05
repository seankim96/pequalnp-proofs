# L-meta-2625 · Case 35, completion of first OR rank 8

Resumed from fork commit `d3afd1005b8c20cabc731c7d18b13aeb1deb4714`. The project map dated 2026-12-05 02:22 UTC listed L-meta-2625 as a conjecture. The targeted standard desk request returned no available lease. The account had no open PR on upstream. PRs #7762 and #8170 had merged with acceptance comments and no outstanding reviews. [Project map](https://data.pequalnp.com/data/map/program/meta_complexity.d1fa3c7565b2.json)

## Lean result

Fix two row selections in a nonempty indexed family of equally sized positive packs, each with its designated negative pivot. A conjunction mask realizes one selection if it misses every pivot and hits exactly the specified row in each pack. The new theorem characterizes the existence of two realizing masks with disjoint selections. It suffices to test the specific two masks obtained by intersecting all the selected input rows for each operand. Any realizing mask is contained in this intersection. Enlarging the mask preserves every required hit and can only remove hits elsewhere. The converse uses the two canonical masks as witnesses.

This refines the tight-packing operand matching theorem from the preceding checkpoint. It characterizes local operand signatures. Other positive and negative rows can still distinguish operands with the same signature. The search below keeps the distinct operand truth columns.

Pinned Lean 4.36.0 and the repository checker returned **ACCEPTED (check)** for `PEqualNP.Research.PlaneTightTransversalMasks`. The kernel rechecked 2,151 constants with axioms `propext` and `Quot.sound`. Manifest hashes matched the new source (SHA-256 `23561809528568e83d33ed4ca6a8052c01bab50042673a4ed2bbf88abc14070a`) and all 94 definition modules. The checker, toolchain pin, Lake files and definitions matched upstream `217a9b33688956c2700ad1c3759af5230108ef75`. The standalone fork commit is exactly one file ahead of that base. The theorem is auxiliary and the desk offered no eligible cut. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/217a9b33688956c2700ad1c3759af5230108ef75...seankim96:research/l-meta-2625-tight-transversal-masks)

## A minimal family of packing constraints at (8, 369, 2523)

Fix Case 35's 17-gate prefix, 19 total guard reads and a suffix allocation of 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. Inputs to the first two suffix ORs may be guard-masked. Subsequent ORs can use arbitrary nonempty conjunctions and fan-out is unrestricted. First rank 8 is wire 30 OR (wire 19 AND guard wire 32). Ranks are indices in the sorted local menu on 52 positive and 468 negative rows. The fourth suffix OR would leave at most 16 ORs.

Only negative pivots 48 and 200 have 18-row packings in this bank. Taking one pack per pivot and intersecting selected rows yields 36 distinct masks, 18 realizable signatures and 153 unordered disjoint signature pairs. Of the 4,753 canonical operand pairs (4,364 distinct OR outputs), 506 pairs or 504 outputs survive these two packs.

Two independent algorithms then impose every size-18 packing. The first searches induced graphs for a packing avoiding an operand or containing a shared hit, using 160 distinct queries. The second lists all 640 packings at each pivot, validates every packed pair on raw input rows, and checks the operand pairs directly. Both retain exactly the same 248 pairs, yielding 248 distinct outputs. A suite of **three packings** attains the full filter. The best single pack leaves 751 pairs and the best two leave 269, established by testing every unordered pair of the 1,280 packing filters. Three is the minimum for reproducing this filter on this fixed menu. Applying the canonical intersection calculation directly to the saved three packs gives 36 intersections and 18 realized signatures. The independent full cover screen rejects all 4,364 outputs.

Clique search budget was 15,000 nodes per pivot or induced graph. Full clique enumeration was capped at 2,000,000 nodes per pivot, using 111,587 and 118,769 respectively. The full packing replay used a 240-second wall limit. The computation completed with zero UNKNOWN queries. The separate raw-row replay for the entire (8,369) branch, with a 360-second wall budget, matched every candidate digest and survivor list: 15 of 4,112 third outputs, two of 64,103 fourth outputs and zero of 8,728 fifth outputs survived.

## Smallest negative test suite for the fourth-OR cover screen

Holding the 52 positive rows and the bank at (8,369,2523) fixed, the minimum number of negative rows needed by the existing single/joint cover screen to reject every fourth output is **six**. One optimum consists of negative indices 46, 48, 197, 254, 306, 316. On those rows the menu projects to 4,357 distinct outputs. The single-pivot cover rejects 4,024 and the simultaneous cover rejects 333. On the full 468-negative bank the corresponding counts are 4,120 and 244 across 4,364 outputs.

Only 40 original negative rows have cover cost at least 17. Every other row has cost below 17 even before adding the fourth output, so it cannot enter the single or tight joint cover test. For the lower bound on the number of tests, the certificate provides 23 full-menu outputs, each with a family of negative rows on which it survives. Any successful suite has to intersect the complement of each such family. An independent replay rebuilds each single-cover cost, checks the joint cover directly, and verifies that no five pivots hit all 23 complements. Its memoized hitting-set check visited 49 distinct subproblems. The six-row projected menu is checked independently. Removing one row from the optimum or deleting the lower-bound witnesses caused the replay to reject the altered record. Enumeration and certificate replay each used a 240-second budget and completed. This is a minimum for this particular screen on the fixed bank. Survival under a five-row test does not construct a circuit.

## First rank 8 and resume point

| Next OR | Nodes | Candidate outputs | Retained | UNKNOWN |
| --- | ---: | ---: | ---: | ---: |
| fourths | 874 | 3,776,581 | 161 | 0 |
| fifths | 161 | 729,382 | 0 | 0 |

Each continuation had a 150-second wall budget with eight workers per shard. An expired node remains UNKNOWN. All 874 representatives completed. The assembler checked 1,193 signed substitutions on all 520 rows and exhausted the previous 2,067 pending paths. With the earlier passes this closes all 2,510 second choices at first rank 8 under the given restrictions. Eight Case 35 regression tests passed, and one complete node from each nonempty continuation shard was replayed with both hashes.

The global first-rank update closes [8, 863, 1231]. Of 2,449 first choices, 1,126 remain, with 960 sufficient representatives and 166 conditional transfers. First rank 9 is next. Of its 2,510 second choices, 230 survive the initial screen, with 209 sufficient representatives. Resume at **(9,61)**. The closure and minimal packing suite are finite computational results. The unrestricted 63-gate lower bound remains open.

## Reproduce

```sh
p=research/results
timeout 240 python research/order3_case35_first8_transversals.py | cmp - "$p/case35-first8-transversals-212.json"
timeout 240 python research/order3_case35_first8_negative_suite.py | cmp - "$p/case35-first8-negative-suite-212.json"
timeout 240 python research/order3_case35_first8_negative_suite.py --audit "$p/case35-first8-negative-suite-212.json" | cmp - "$p/case35-first8-negative-audit-212.json"
timeout 360 python research/order3_case35_first8_transversals.py --replay | cmp - "$p/case35-first8-root369-replay-212.json"
python research/order3_case35_continuation_frontier.py "$p/case35-first8-final-211.json" "$p"/case35-first8-fourths-*-212.json "$p"/case35-first8-fifths-*-212.json "$p/case35-first8-reps-211.json" | cmp - "$p/case35-first8-final-212.json"
python research/order3_case35_completed_first.py "$p/case35-twenty-or-first-frontier-210.json" "$p/case35-first8-final-212.json" | cmp - "$p/case35-twenty-or-first-frontier-212.json"
PYTHONPATH=research python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneTightTransversalMasks.lean research/statements/PlaneTightTransversalMasks.txt check
```
