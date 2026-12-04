# L-meta-2625 — Capacity of a single signature color class

## Checked theorem

For a monotone fan-in-two circuit with at most k OR gates, select negative pivots that each admit a size-k packing of positives. A packing means that for each pair of its positives some selected pivot contains all their common input bits. The theorem assigns each pivot one of k+1 colors. Every monochromatic family admits packings of size at most k, except for a single distinguished color whose capacity is k+1. Both the number of pivots in the family and the number of AND gates are unrestricted.

The single-pivot bound leaves at most one true OR in each pivot's signature. The first true index determines the entire signature, with the common signature length serving as the distinguished color. Since joint packing capacity is at most one plus the count of false ORs, an ordinary color loses one unit of capacity. The previous pairwise coloring theorem used only size-(k+2) conflicts; the new conclusion also controls size-(k+1) packings of arbitrary ordinary-color families.

Repository checker **ACCEPTED (check)** on the pinned Lean 4.36.0 toolchain, rechecking 2,193 constants. The source manifest matched the submitted file and 94 upstream definition modules at `4fd4541fb455e3ab9bbd5efa33b502ab2fd0aa00`. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/4fd4541fb455e3ab9bbd5efa33b502ab2fd0aa00...seankim96:research/l-meta-2625-near-tight-class-capacity).

## Application to Case 35

Resume at `d91a4e52223ed2fa954e19f5a390dc6156d7858f`. Fix the 17-gate prefix and the 46-gate suffix allocation of 20 ORs, 17 ANDs reading the guard and nine other ANDs. Across the whole circuit assume 19 guard reads. Fix the first suffix OR to (28,34). Search uses 52 positive and 468 negative rows. Grant free conjunctions and fan-out after the second OR. At the second OR k=18 remains, and at the third k=17.

For all 143 previously open second ORs, a partition satisfying the stronger theorem exists on every pivot with a size-18 single-pivot packing. A separate replay recomputed all eligible pivots and checked each entire color class with a different clique decision algorithm and independently constructed pair-incompatibility masks. It checked 5,885 pivot occurrences across 1,990 classes. Checking the whole class suffices for its subsets. These partitions witness feasibility of the necessary condition only.

The constructive search uses 5,000 nodes per packing call. It tries first-fit class assignments, then enumerates candidate classes and solves a set-cover problem if necessary. The latter is capped at 150,000 candidate extensions and 150,000 cover nodes, with a 60-second wall cap per partition. Each returned partition is checked against the maximum allowed packing size; a timed-out test cannot validate a class. Seven of the 143 root partitions needed the exact fallback. The continuation census uses the existing joint-cover enumerator, four workers and a 90-second wall cap per node, retaining timeouts as UNKNOWN.

The project map at 2026-12-04 16:29 UTC still listed the unrestricted 63-gate problem as a conjecture. The desk did not grant this session a lease. PRs 7762 and 8170 had been merged and had no outstanding review requests.

## Third-OR exclusions from the theorem

For the 127 third choices that survived the previous cover test, the new class-capacity criterion excludes **62** with k=17. The other 65 admit an explicit partition. For each exclusion a second implementation recomputes eligible pivots, constructs all maximal ordinary and neutral classes by increasing subset size, and encodes the cover by at most 17 ordinary classes and one neutral class as SAT. Pinned CaDiCaL returned UNSAT on all 62 encodings with a 45-second wall budget per call. A positive control with known classes at (1631,2519) returned SAT. The replay checked 6,676 pivot occurrences, including 1,042 explicit classes across the 65 feasible partitions. No solver timed out.

In particular (1631,3070) and (1631,3089) are impossible by the new criterion, while (1631,2519) passes it and is excluded by the fourth-choice census. All surviving third choices under ranks 1707 and 1718 are excluded immediately by the new capacity test. The generic implication has a Lean proof. Its concrete packing and SAT applications are independently replayed finite computations.

## Enumerated frontier

| OR chosen in suffix | Nodes completed | Choices examined | Remaining choices |
| --- | ---: | ---: | ---: |
| Third | 24 | 100,651 | 127 |
| Fourth | 127 | 552,208 | 34 |
| Fifth | 34 | 154,808 | 0 |

Rank 1631 had 4,209 third choices. Its remaining ranks 2519, 3070 and 3089 had respectively 4,288, 4,290 and 4,465 fourth choices. All failed. In total the independent continuation census closes all 24 selected second roots. A further signed substitution closes rank 1742 using the already closed rank 1718 and wire 41 as a conjunction factor. All 520 substitution inequalities are checked in the frontier assembler. This leaves 118 second roots starting at 1729. The coloring results overlap these exclusions and should not be added to this count. All 24 third-level nodes were rerun, with additional replay samples for the fourth and fifth levels. All five existing case-35 regression tests passed.

## Reproduction

From the research checkout with Bash, point `CADICAL` to the CaDiCaL executable distributed with the pinned Lean toolchain.

```sh
p=research/results
run=research/order3_case35_twenty_or_continuations.py
python "$run" --parent "$p/case35-twenty-or-frontier-200.json" --count 24 --verify "$p/case35-next-thirds-201.json"
python "$run" --expand "$p/case35-next-thirds-201.json" --count 127 --verify "$p/case35-next-fourths-201.json"
python "$run" --expand "$p/case35-next-fourths-201.json" --count 34 --verify "$p/case35-next-fifths-201.json"
python research/order3_case35_continuation_frontier.py "$p/case35-twenty-or-frontier-200.json" "$p"/case35-next-{thirds,fourths,fifths}-201.json | cmp - "$p/case35-twenty-or-frontier-201.json"
python research/order3_case35_near_tight_partition.py "$p/case35-twenty-or-frontier-200.json" --count 143 | cmp - "$p/case35-neutral-families-201.json"
python research/order3_case35_near_tight_partition.py "$p/case35-next-thirds-201.json" --expand --count 127 | cmp - "$p/case35-third-families-201.json"
python research/order3_case35_partition_replay.py "$p/case35-neutral-families-201.json"
python research/order3_case35_partition_replay.py "$p/case35-third-families-201.json" --solver "$CADICAL" --write /tmp/case35-audit-replay.json
cmp /tmp/case35-audit-replay.json "$p/case35-third-family-audit-201.json"
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneNearTightClassCapacity.lean research/statements/PlaneNearTightClassCapacity.txt check
```
