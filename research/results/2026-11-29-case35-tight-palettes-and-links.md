# L-meta-2625 — OR(4,8), clique palettes and deletion witnesses

Continues fork checkpoint `4083c391cf3071b25e1db67915f5c6a2a70e5c05`. The public map snapshot at 07:33 KST on 29 November 2026 listed L-meta-2625 as a conjecture. The standard desk returned no assignment for this unit (“not open”). There was no lease to renew or release. We checked the 90 fork branches and four closed upstream PRs of seankim96. Intake accepted and upstream merged [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170). Neither had an outstanding review request. The new one-file research lemmas are on the fork.

## Exclusion under a fixed prefix

Take case 35 at size 63 with exactly 19 ANDs reading wire 32, ten ordinary ANDs and a suffix OR budget of 19. Starting from the parent through AND(7,41), append AND(3,15), OR(12,42), OR(4,8). Allow independent and dependent OR operands for the sixth ordinary AND. The starting frontier has 830 independent products and 216 dependent products, 991 distinct, 438 maximal (decompressed SHA-256 `d9fbb31d6d9fb7d434f76709e156e56152b113aaba5a2a1590fb3ba676823e65`).

Four workers processed groups of up to four products, bisecting unsuccessful groups. Replaying 204 certificates established an OR floor of 20 in 151 records and 21 in 53. This left 15 independent and 7 dependent products, 22 distinct, of which 7 were maximal. The residue digest is `cb8b004fd06e6380f76ef4cfcc815e13cc704f5c6a1231af9df42e0c77e4291b`. Weighted search used a 12-second single-thread HiGHS limit per objective. Seven further certificates each established a floor of 20. All exceed the budget of 19. Fresh enumeration of 3,711,450 independent and 344,823 dependent pairs reproduced the empty frontier (digest `ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544`). The separate direct 90-second pinned CaDiCaL synthesis query with at least 19 guard reads returned **UNKNOWN**, 56 encoded rows, zero decoded candidates. The exclusion comes from replay of the floor certificates.

The ledger now covers **60 of 78 raw pairs, 1,268 of 2,585 columns**. The 5,897 rank records have digest `790f242d05d24a17648861342c4a429b51f27b0b632868216035260772e1f584`. Resume at **OR(4,7)** with 861 independent and 200 dependent products, 988 distinct and 391 maximal. Its freshly regenerated frontier digest is `8990f6c30cad77ec72dcdbff1c5088ee69c134a9ddbe4479e37896b67e3fc4a0`.

## Three fifth-receiver graphs on the separate OR(1,10) prefix

Start from the previous forced-color quotients for layout indices 87, 188 and 201. On a full 13-clique each color occurs exactly once. Pin part of the clique. Its common neighbors use only the colors from the rest of the clique. Exhaustive small-graph coloring on this common neighborhood can rule out the equality of two colors. Such a pair becomes an edge in the next inference. Search tried 3 to 9 available colors, up to 115 seconds per graph, 3,500 search nodes per baseline query and 1,800 per equality or inequality probe. The Python verifier independently replays all accepted inferences by exhaustive branching and unit propagation.

A separate verifier lifts the numerical conclusions about deletion back to the original 468-row graphs. Each stored partition assigns every row exactly one of 13 colors. The verifier enumerates every same-color edge and checks that the indicated deletion covers them all. It also verifies a surviving 13-clique in the original graph. Together these certify the exact chromatic number after deletion.

| Layout index | New forced inequalities under a 13-coloring | Stored partitions | Rows deleted (zero-based) | Exact chromatic number after deletion | Full graph |
| --- | ---: | ---: | --- | ---: | --- |
| 87 | 39 | 37 | 4 and 262 | 13 | 13–14 |
| 188 | 14 | 26 | 4 and 25 | 13 | 13–14 |
| 201 | 13 | 17 | 249 | 13 | 13–14 |

In particular, every induced subgraph of graph 201 that requires 14 colors must contain row 249. The data for graphs 87 and 188 establish sufficient two-row deletions. Across the 240 original projections, 179 still have exact value 13, 58 have exact value 14 and three remain unresolved.

A Hall-domain split to depth three yielded 12, 16 and 14 leaves respectively. CaDiCaL received 12 seconds per leaf. All 42 returned UNKNOWN; the replay checks that the children cover every remaining color. Additional searches per graph included twelve 14-second warm-start queries alternating pinned CaDiCaL and Kissat, and two 90-second Z3 queries. All returned UNKNOWN. Population searches (150 and 130 seconds), bounded repairs (195 seconds per graph, 1.6 seconds per local query), and Kempe-component moves (96 seconds per graph) produced the deletion witnesses. A conflicting partition contributes only the explicitly checked result after deletion.

## Lean and replay

The pinned Lean 4.36.0 project checker on upstream `2db5f9b9e07e5718049ecc57a7462241fbf7a532` returned **ACCEPTED (check)** for both general lemmas. The plain-source guard passed, all 87 definition file hashes in each manifest matched the base, and the theorem file hashes matched the checked sources. Kernel rechecks used only propext, Classical.choice and Quot.sound.

| General theorem | Constants rechecked | Source SHA-256 |
| --- | ---: | --- |
| [PlaneReceiverTightPalette](https://github.com/seankim96/pequalnp-proofs/commit/c806cbd3794f7187c402952a096e951518894e1d) | 1,716 | `f03056d2f03898bc4d8c81067c9e33c8d9261ed49f9035c89373053b640c3900` |
| [PlaneReceiverPaletteLink](https://github.com/seankim96/pequalnp-proofs/commit/f68a515847a15a2567839b59a85237a679b9d9b3) | 1,715 | `db57746ffebbdd1762263c489d1b13b2184738c75e1f95c7bcee2e069294d0d8` |

The first theorem bounds the size of a clique by the size of its joint palette and excludes an exhausted palette from every common neighbor. The second constructs the induced coloring on the common neighborhood of any chosen part of a full clique. Concrete circuit and coloring records were verified by finite certificate replay. The unrestricted 63-gate lower bound remains open.

Run the following from the research checkout with the pinned CaDiCaL on PATH. For the last two commands, use the stated upstream checkout with the indicated Lean source and statement file copied from the research checkpoint.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-61.json.gz d0cd4616666fdc279eb56cfe3af40e1b0ab72d57e4b5b30ffd82cdcd7efd1b0f 62 --pair 4 8 --fresh
python research/order3_case35_palette_links.py
python research/order3_case35_hall_cubes.py --solver cadical
python research/order3_case35_deletion_palettes.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverTightPalette.lean research/statements/PlaneReceiverTightPalette.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverPaletteLink.lean research/statements/PlaneReceiverPaletteLink.txt check
```
