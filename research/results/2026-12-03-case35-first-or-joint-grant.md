# Case 35 · 352 first-OR representatives in the nineteen-OR split

Checkpoint 161, L-meta-2625. Parent `9b4b4d579bbfcbac9833934331cf23daccc3b8f8`. The [project map](https://data.pequalnp.com/data/map/overview.defcba9edea3.json) lists the exact problem as a conjecture. The desk returned `not_open / set_aside`, with three live reductions. Neither an assignment lease nor an upstream PR was opened. PRs #7762 and #8170 had merged.

## Scope

Retain the seventeen-gate physical prefix of case 35. In the 63-gate split with nineteen guard reads, the 46 suffix gates consist of seventeen guard-reading ANDs, ten ordinary ANDs, and nineteen ORs. Use the archived 52 positive and 468 negative rows. For this exclusion, enlarge the model to arbitrary free ANDs before, between and after ORs, with arbitrary reuse. Charge one OR for the first suffix OR. The branch must then separate the rows using at most eighteen further ORs from the 43 physical wires and the first output.

Checkpoint 160 left 2,905 maximal representatives. From seed index 2617, the size-320 group constructs a single extra wire that supplies **352** of them. For each target, AND the extra wire with the physical generators containing its positive flags. The replacement is true on every positive flag hit by the target and false on every negative row where the target is false. A monotone continuation can use this stronger wire in the same slot. The extra wire is a computational relaxation; no physical implementation cost for it is assumed.

From the enlarged bank, a negative pivot initially requires nineteen pivot-false wires to cover all positives. This requires at least eighteen further ORs. After extra OR number k, each pivot must have cover size at most 19 − k. At a pivot that would exceed this bound, both operands of the new OR have to be false there and their union must reduce the cover size. Enumerate all eligible ORs of arbitrary conjunctions. Discard a candidate if another feasible candidate dominates it on all signed rows. With free ANDs and unrestricted reuse a dominating candidate can replace it throughout the suffix. Sort the accumulated columns to identify banks with the same future options. If every candidate fails before eighteen additional ORs, that branch cannot yield a circuit in the stated split.

| Seed group size | Actual supplied representatives | Maximum initial cover | Distinct surviving banks after successive additional ORs | Primary wall-time cap |
| --- | --- | --- | --- | --- |
| 256 | 267 | 19 | 91, 131, 17, 0 | 90 s |
| 320 | 352 | 19 | 91, 977, 3,548, 5,079, 2,145, 30, 0 | 300 s |

The smaller group is contained in the larger group. The first 320-seed attempt timed out at 55 s. A retry completed within 300 s. Size 384, 448 and 480 experiments timed out at 55 s and size 512 at 75 s. Their verdict is **UNKNOWN**. All counts above come from completed runs. The size-256 replay, rebuilding the full intersection closure and solving covers from scratch, counted 364, 976, 108 and 0 raw admissible extensions, agreeing on all four counts after dominance pruning.

## Handoff

The accompanying `case35-joint-first-or-frontier-161.json.gz` records both synthetic wire masks, their covered zero-based indices and the 2,553 indices outside the larger group. Indices refer to the decompressed checkpoint-160 archive with SHA-256 `1c86227a9945657a370295a804bc46a70d054c9a56f31ffcf14486b88656e858`. Start the next disjoint search at remaining index 1. These counts describe representatives; they are not counts of all circuits. The unrestricted 63-gate existence question is open.

## Reproduction

Run the Python commands from the fork root. The two proof sources and their standalone statement fixtures can be copied to an upstream checkout at `2be385cbb7fbff6932c0c3d7ee8562d6e380e32d` and checked with its pinned Lean toolchain.

```bash
export OPENBLAS_NUM_THREADS=1
python research/order3_case35_joint_grant.py 2617 320 /tmp/case35-joint320.gz
timeout 300s python -u research/order3_case35_grant_search.py 0 --archive /tmp/case35-joint320.gz --depth 7
timeout 360s python -u research/order3_case35_grant_replay.py 0 --archive /tmp/case35-joint320.gz --depth 7 --workers 6
python research/order3_case35_joint_grant.py 2617 256 /tmp/case35-joint256.gz
timeout 90s python -u research/order3_case35_grant_search.py 0 --archive /tmp/case35-joint256.gz --depth 4
timeout 300s python -u research/order3_case35_grant_replay.py 0 --archive /tmp/case35-joint256.gz --depth 4
```

The independent size-320 replay enumerated every positive-support conjunction directly and solved the augmented-bank cover from scratch at each potentially tight pivot. Its unpruned admissible extension counts were 364, 6,976, 28,497, 36,333, 12,873, 300, 0; all seven post-pruning bank counts matched the primary search. The original serial replay exceeded its 300 s budget after depth three (UNKNOWN for that run). The six-worker replay completed under a 360 s cap.

## Lean checks

The project checker in check mode returned **ACCEPTED (check)** for both statements on Lean 4.36.0. The 94 definition source hashes in each manifest matched upstream. Each result uses only the three allowed axioms. The first result proves the generic canonical-conjunction replacement and signed dominance under every monotone suffix. The second proves that the concrete joint grant supplies all 352 listed columns with signed dominance under every suffix and output. The state enumeration and its zero frontier were checked separately in Python.

| One-file fork contribution | Constants rechecked |
| --- | ---: |
| [PlaneCanonicalFirstOr](https://github.com/seankim96/pequalnp-proofs/commit/48156169b34de0472383447091fa3d13ff55429d) | 2,172 |
| [PlaneCase35JointFirstOr](https://github.com/seankim96/pequalnp-proofs/commit/7a042e0925e357bc36f3f40ac902e3b6ca873b2d) | 2,176 |

```bash
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCanonicalFirstOr.lean research/statements/PlaneCanonicalFirstOr.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35JointFirstOr.lean research/statements/PlaneCase35JointFirstOr.txt check
```
