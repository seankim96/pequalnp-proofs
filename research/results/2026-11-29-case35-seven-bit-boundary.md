# L-meta-2625 · case 35 · the seven-bit boundary

Research parent `8cca053926273f4aec68f67857d3f44f4d8d62ed`. The 2026-11-28 15:27 UTC project snapshot classified the unrestricted 63-gate question as a conjecture. The specific desk request returned no lease for this unit, so this session had none to renew or release. The fork began with 80 branches. All four upstream PRs by seankim96 were closed. PRs [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were merged, and the current review and review-thread lists were empty.

## OR(4,9) in the restricted 63-gate circuit search

Fix the 17 physical gates of case 35, exactly 19 physical AND reads of guard wire 32, ten ordinary AND and nineteen OR gates in the suffix. The first ordinary gates are AND(3,15), OR(12,42), OR(4,9). The fourth and fifth are ORs and the sixth is an AND. Positive and negative test counts are 52 and 468.

There were 828 candidate products (716 independent and 173 dependent, with overlap), including 325 maximal representatives. The grouped search supplied 191 exact certificates, with 126 at OR floor 20 and 65 at floor 21. This left two dependent products. Weighted search supplied two further floor-20 certificates. Integer replay and fresh enumeration of 3,681,541 independent and 342,619 dependent layouts left both frontiers empty. Four workers used groups of four, bisecting failed groups; greedy negative cliques and exact positive packing had no per-packing time cap. The two weighted objectives used HiGHS with one thread and 12 seconds per objective. Direct CaDiCaL on the separately encoded synthesis query (at least 19 guard reads, all positives, 56 encoded rows) reached its 90-second limit with zero decoded candidates: **UNKNOWN**.

## Minimum free bits for every single physical operand

Use the starting graph reconstructed from the 52 positive flags and 468 distinct negative tests, after removing edges separated by the earlier AND(3,15). A further AND receiver with operands x,y removes a base edge precisely when both operands distinguish the endpoints. If y is freely chosen, its best possible choice is y=x: all cross-x edges are removed and all within-x edges must survive for every y. Thus the optimal color count is the larger chromatic number of the two x fibers. A 133-clique gives a fiber of size at least 67 for every Boolean x; a global proper 133-coloring bounds both fibers from above. The only possible minimum bit widths are seven and eight.

With OR(4,9) fixed, enumerate the 2,713 eligible fourth OR columns and every fifth OR that can depend on a fourth output (including guard masks). Across both positions there are 58,831 distinct physical 520-row truth columns and 35,793 unordered negative-row splits. Exactly **56,870 columns require seven free bits** at their best partner and **1,961 require eight**. Among the fourth choices the corresponding counts are 2,533 and 180. An eight-bit single operand forces eight bits for every partner, accounting for 472,230 of 3,681,541 independent pairs and 28,669 of 342,619 dependent layouts. These are certified counts from the single-operand test; they need not exhaust the eight-bit layouts.

The existing 36 base cliques and universal 133-coloring settled all but 835 unordered splits directly. For the undecided fibers, 746 explicit greedy colorings, 83 greedy cliques and six further cliques from single-thread HiGHS (15 seconds per objective) resolved the threshold. The replay checks clique edges and fiber partitions using integer operations. The CSV gives one result per complete physical truth column.

## One physical pin attains the seven-bit threshold exactly

Take the fourth OR to be `(wire 5 AND guard 32) OR wire 15`. There is a 128-clique on a single fiber of this pin. On every one of its 2,851 physically available fifth OR columns, we checked the actual two-operand graph, allowing arbitrary residual colors. Exact outcomes:

| Fifth OR truth columns | Exactly 128 colors | At least 129 and at most 133 colors |
|---|---:|---:|
| 2,713 independent | 2,533 | 180 |
| 138 additional dependent | 136 | 2 |
| Total | 2,669 | 182 |

In particular, fixing this physical fourth operand attains the best *bit width* that a freely chosen partner of each fifth operand could attain, on every fifth column. For 2,669 columns the exact chromatic number is 128. In the upper group the bit width is eight. Free residual bits still have no gate synthesis constraints.

Across 2,083 distinct unordered fifth splits, 1,367 greedy colorings and 34 greedy cliques sufficed directly. Another 33 fiber cliques supplied lower bounds. HiGHS search with 15 seconds per objective produced 530 integer colorings and two cliques; the final 117 queries returned SAT within a 10-second CaDiCaL limit each, with every 128-color assignment decoded and rechecked on the full graph. No timeout was counted as a verdict. The saved certificates let the finite census replay without an external optimizer.

## Lean statements

The reference is upstream `58bdeaf24d33acf5eadaebce31775103925388a7` with pinned Lean 4.36.0. The checker runs against an independently supplied statement for each one-file proof.

- [PlaneReceiverCliquePalette](https://github.com/open-goat/pequalnp-proofs/compare/58bdeaf24d33acf5eadaebce31775103925388a7...seankim96:pequalnp-proofs:research/l-meta-2625-receiver-clique-palette) computes the exact number of colors needed on a single base clique cut by two Boolean operands. If nᵢⱼ counts the four operand cells, the cost is max(n₀₀,n₁₁) + max(n₀₁,n₁₀). Opposite cells can share labels; distinct diagonals require disjoint labels. The Lean indices are diagonal and side, with injective labels within each cell.
- [PlaneMaskedFiveFifteenThreshold](https://github.com/open-goat/pequalnp-proofs/compare/58bdeaf24d33acf5eadaebce31775103925388a7...seankim96:pequalnp-proofs:research/l-meta-2625-masked-five-fifteen-threshold) gives an explicit physical optimum. Every Boolean partner of the masked pin requires at least 128 colors. OR(0,11) attains exactly 128. The source verifies a positive flag on all 8,128 pairs of clique vertices, reconstructs all 17 physical gates and verifies the coloring for all 624 negative orbit parameters (including repeats).

## Reproduction

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_free_partner_width.py verify
python research/order3_case35_masked_five_fifteen.py
```

Each numerical classification concerns the stated receiver or circuit restrictions. The unrestricted 63-gate decision remains open.

The official checker returned **ACCEPTED (check)** for both statements. It rechecked 1,720 project constants for the clique palette theorem and 2,028 for the fixed-pin threshold theorem. All 87 definition hashes and both sole proof-module hashes matched the source. Only propext, Quot.sound and Classical.choice occurred; both files passed the upstream plain-source check. The checker command for each file was `node tools/check-lean.mjs lean/PEqualNP/Research/NAME.lean PATH/TO/NAME.txt check`. The 2,851-column census is separately replayable as a finite computation. The second Lean theorem checks the partner-independent lower bound and its particular attaining witness.

No upstream PR was opened without a project lease. The public snapshot generated at 15:38 UTC continued to list L-meta-2625 as conjecture.

## OR(1,7) and the cumulative branch census

At the intermediate checkpoint 4,052 cumulative rank records closed 51/78 raw pairs. The next OR(1,7) branch began with 956 distinct products (827 independent and 176 dependent, 469 maximal). The same grouped search and integer verifier returned 196 certificates: 78 with floor 20 and 118 with floor 21. No products survived, so the weighted queue was empty. The separate 90-second CaDiCaL query also returned UNKNOWN with 56 encoded rows and zero decoded candidates.

To repeat the combined frontier replay:

```sh
OPENBLAS_NUM_THREADS=1 python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-54.json.gz d473be1febd9443b9da9f7024c2405e3f3352f61579c40cf29092c1ff7ecf718 55 --pair 4 9 --pair 1 7 --fresh --write-to /tmp
```

Fresh enumeration independently confirmed an empty OR(1,7) frontier over 3,673,405 independent and 341,905 dependent layouts. Together the two branches add 389 records, bringing the archive to 4,248 records (decompressed SHA-256 `59150c14c62962f39f0dcc5d0839e1fdf6621f4ddf3395063aeb089facb8c98c`). Coverage is now 52/78 raw pairs and 1,260/2,585 third-gate columns. Resume at **OR(1,4)**: 754 independent and 210 dependent candidates, union 913, including 455 maximal representatives. Its frontier digest is `a38d7bc5d0359c28855678dd851f2a8c25c60568b0b2a5a7edca86cc981dae4c`.
