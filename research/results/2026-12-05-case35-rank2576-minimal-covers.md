# L-meta-2625 · Case 35 after OR ranks (14, 61)

Starting fork checkpoint `000ccc1106b0b3596ecce8801f62d5ca83a8b220`. The upstream [map](https://data.pequalnp.com/data/map/program/meta_complexity.d7f9d49e7893.json) still lists the unrestricted question as a conjecture. The standard desk offered no unit. PRs #7762 and #8170 were merged with accepted checks and had no outstanding review. The account had zero open upstream PRs.

The computation fixes the previously recorded 17-gate prefix and 19 total guard reads. The suffix inventory is 20 OR, 17 guard-reading AND and nine ordinary AND gates. The tests consist of 52 positive and 468 negative rows. Each row index, wire and rank below is zero-based. OR ranks are relative to their current bank. Rank 14 gives wire 36 OR wire 37, rank 61 gives wire 12 OR wire 42, and third rank 2576 gives wire 8 OR wire 22.

## Formal result at (14, 61, 2576)

For the resulting 46-wire bank, fix all 52 positive rows and negative pivots 46 and 198. A flat DNF consists of 18 conjunction masks. Two explicit DNFs satisfy these constraints. Every other satisfying 18-term DNF accepts the entire truth set of at least one of the two, on every input mask. This universal inclusion is the Lean statement. The theorem quantifies over arbitrary conjunctions and allows repeated terms.

The proof uses 18 groups of positive rows. A term covering the anchor of one group and a row of a different group would accept a pivot. The 18 anchors therefore exhaust all term positions. Each group's term must accept every private row of that group and hence its bit mask lies inside their intersection. One more positive (row 32) must be assigned to a group. All groups except 7 and 8 would force a pivot false positive. Intersecting that group's mask with row 32 gives the two extremal menus. The replay rebuilds all wires from the prefix and derives the groups by enumerating pairs of bits absent from the two respective pivots. It checks the four literal lists in the recorded theorem against the reconstruction.

| Menu chosen to cover row 32 | Rejected original negative indices | False positives out of 468 |
|---|---|---:|
| Group 7 | 46, 101, 104, 106, 198, 199, 224 | 461 |
| Group 8 | 46, 196, 198, 199 | 464 |

The table is an exhaustive evaluation of the two concrete menus. Rows 101 and 196 witness incomparability. Universal inclusion now gives a sharp minimum of 461 false positives **for flat 18-term DNFs subject to these pivots**. The 520-row evaluation and the identification of the bank with the circuit prefix were replayed separately in Python. Shared-gate DAGs have a different search space.

## Continuation search

| Canonical grant | Nodes | Candidate visits | Retained |
|---|---:|---:|---:|
| Third OR | 1 | 4,364 | 15 |
| Fourth OR | 15 | 67,842 | 2 |
| Fifth OR | 2 | 9,812 | 0 |

At the focus node (14,61,2576) all 4,450 fourth candidates were excluded. The two fourth choices requiring a fifth-level replay were (2720,3937) and (3697,2792), each with 4,906 children. Under the recorded Case 35 assumptions this closes second rank 61. The previous dominance certificates also discharge second rank 396. There are 231 remaining second ranks and 2,120 retained paths, comprising 851 representatives and 1,269 conditional transfers. All transfer substitutions were checked on each of the 520 original rows. Next representative for the fourth OR is **(14,82,2641)**.

The enumeration allowed 150 seconds per node. Each packing search allowed 10,000 clique nodes. Each CaDiCaL call had 120 seconds and each pinned Lean Std LRAT replay had 90 seconds. All 18 evasion CNFs were UNSAT with verified LRAT certificates. All 17 fixed-survivor controls were SAT and their models satisfied every clause. A second end-to-end replay gave the identical proof ledger, including CNF and LRAT hashes. These are outcomes for the evasion encoding only. The root-to-leaf coverage was checked by rebuilding each canonical menu and matching the next ledger's parents to all preceding survivors. Eight Case 35 regression tests passed. No enumeration or evasion node ended UNKNOWN. The extremal-menu calculation uses exhaustive finite sets without a SAT solver.

## Reproduce

With the pinned Lean 4.36.0 toolchain (including CaDiCaL) on PATH, run from the repository root:

```sh
p=research/results
python research/order3_case35_rank2576_minimal_covers.py | cmp - "$p/case35-first14-r61-r2576-covers-222.json"
python research/order3_case35_first10_certify.py --first-rank 14 --second-rank 61 | cmp - "$p/case35-first14-r61-proofs-222.jsonl"
python research/order3_case35_continuation_frontier.py "$p/case35-first14-frontier-221.json" "$p/case35-first14-r61-fourths-222.json" "$p/case35-first14-r61-fifths-222.json" "$p/case35-first14-reps-221.json" | cmp - "$p/case35-first14-frontier-222.json"
python research/order3_case35_third_representatives.py "$p/case35-first14-frontier-222.json" | cmp - "$p/case35-first14-reps-222.json"
PYTHONPATH=research python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Rank2576MinimalCovers.lean research/statements/PlaneCase35Rank2576MinimalCovers.txt check
```

The pinned checker, build configuration, verifier, and definitions matched upstream `40b8f729d04bb6952ce53484acf44c99ade258cc`. The manifest matched the proof source and all upstream definition modules. Checker summary:

```
manifest 1 94 a3ae4e378aa72c39e3334b7a2d4a2da875009a9e77e4b24a49cbbeea57e422d9
ACCEPTED (check): PEqualNP.Research.PlaneCase35Rank2576MinimalCovers; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2160 constants
```

The fork hosts a [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/40b8f729d04bb6952ce53484acf44c99ade258cc...seankim96:research/l-meta-2625-rank2576-minimal-covers). This is a supporting result prepared while no standard unit was available.
