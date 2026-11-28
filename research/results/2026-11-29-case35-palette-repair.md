# L-meta-2625 — two case-35 prefix exclusions and local coloring repairs

Continues fork commit `ca89f124e2d24a1eb8645ca96dca8221125fdbb1`. The public map at 08:34 KST on 29 November 2026 listed the unrestricted 63-gate question as a conjecture. The targeted standard desk request for seankim96 returned no lease (“not open”). No lease was renewed or released. The 92 initial fork branches and four authored upstream PRs were checked. [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were accepted, merged, and had no outstanding reviews. The new research theorem is preserved as a one-file branch on the fork.

## Fixed size-63 case

Take case 35 with exactly 19 AND gates reading wire 32, ten ordinary AND gates and a suffix OR budget of 19. Continue the parent prefix through AND(7,41), AND(3,15), OR(12,42). Fix the next gate to one of the following ORs. Both independent and dependent OR operands for the sixth ordinary AND are included.

| Final gate | Initial independent / dependent / distinct / maximal products | Group certificates at OR floors 20 / 21 | Residue | Additional weighted certificates |
| --- | --- | --- | --- | --- |
| OR(4,7) | 861 / 200 / 988 / 391 | 96 / 62 | 2 dependent products | 2 at floor 20 |
| OR(0,4) | 699 / 215 / 851 / 283 | 50 / 98 | Empty | 0 |

All floors exceed the OR budget of 19. The group search used four workers, groups of four and bisection of unsuccessful groups. Weighted HiGHS objectives used a 12-second limit and one thread apiece. The two starting frontier SHA-256 digests (decompressed bytes) were `8990f6c30cad77ec72dcdbff1c5088ee69c134a9ddbe4479e37896b67e3fc4a0` and `f4ff99678cdd9e965a5f971a7d9073e7a8d5402ca89bac6de5a6e926c6dfb199`. The first intermediate residue had digest `d31f661cfb6bce7adb1c15e6589ffe7932d018958c0031b93202a6b681264c4d`; both final frontiers have digest `ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544`.

Direct synthesis on each prefix required at least 19 guard reads, used all positive tests and negative seeds 1 and 2, and ran pinned CaDiCaL for 90 seconds. Each query encoded 56 rows, found zero decoded candidates, and returned **UNKNOWN**. The two exclusions follow from replaying the 308 floor certificates and re-enumerating the layouts.

Fresh enumeration checked 3,695,121 independent and 343,539 dependent pairs for OR(4,7), and 3,686,970 independent and 342,870 dependent pairs for OR(0,4). Both returned empty. Cumulative coverage reached **62 of 78 raw pairs and 1,270 of 2,585 columns**. There are 6,205 verified rank records, decompressed SHA-256 `de2b4d9357ecf7f913e1665fbf8eee41459eda06f2549ad284ae18f977f383b6`. Resume at **OR(3,4)** with 568 independent and 203 dependent products, 723 distinct and 311 maximal. Its freshly regenerated frontier has digest `b9c2ac3e2dc25b86f8bec536d7af47f2426c780f12da63a2f749e32d10395b14`.

## Frozen-class repair on the separate OR(1,10) prefix

For each of the three unresolved fifth-receiver graphs, select one near-coloring of the original 468 rows from checkpoint 62. Fix the 13 original color class labels. For a mask U of labels, keep all classes outside U exactly intact, and recolor the union of the classes in U using only labels in U. Every repaired graph under this operation is a coloring of all 468 rows. If a mask cannot repair the graph, none of its subsets can. The result also applies after arbitrary global renaming of a prospective coloring: matching classes can always be aligned before choosing the mask.

| Layout | Witness index in checkpoint 62 (zero-based) | Masks remaining after conflict and clique checks | Masks remaining after all certificates, out of 8,192 | Minimum number of original classes any repair must change |
| --- | ---: | ---: | ---: | ---: |
| 87 | 0 | 846 | 384 | ≥8 |
| 188 | 25 | 52 | 22 | ≥9 |
| 201 | 0 | 208 | 75 | ≥9 |

These are lower bounds on the distance from three specific partitions. No valid 13-coloring was found. The original graphs each have chromatic number between 13 and 14. The inherited atlas still contains 179 exact 13s, 58 exact 14s, and these three open layouts. A remaining mask is a candidate for search. The sole remaining nine-label mask for layout 188 is 0x7eb (labels 0, 1, 3, 5, 6, 7, 8, 9, 10). Smallest remaining examples for 87 and 201 are 0x5e7 and 0xdbb respectively.

The verifier checks all 8,192 masks in each graph, including empty and full masks. A monochromatic edge in a frozen class disqualifies a mask immediately. In the induced graph on the free classes, verified cliques larger than the number of free labels give further exclusions. For k free labels, two nonadjacent vertices sharing a (k−1)-clique must have the same color. The verifier checks each such clique, identifies its two common neighbors, and takes the union of their neighborhoods. A larger clique in the quotient, or an ordered unit-propagation refutation of its k-coloring encoding, certifies the exclusion. The encoding can peel vertices of degree below k and fix the color names on an explicitly checked clique. Search-generated certificates are reduced to those needed for maximal masks. The final ledger replays 2,811 identifications in 58 certificates. Of these certificates, 32 end in a clique and 26 in a refutation. Eleven large refutations are regenerated using the pinned solver and checked by both SHA-256 and unit propagation. Shortening a required common clique and deleting the final refutation were each rejected in corruption tests.

Solver budgets per graph included a 190-second direct induced-graph phase with up to 4 seconds per CaDiCaL query and a 4 MiB raw proof cap. Contraction discovery used 130 seconds at up to 280 ms per mask, then 100 seconds at up to 3.6 seconds per mask. Further contraction-plus-SAT trials used up to 20 masks with 8 seconds and 5 MiB per query, then up to three masks with 30 seconds and 100 MiB per query. Unretained or oversized traces and timeouts supply no exclusion. The ledger records trial outcomes. For guaranteed replay of the larger stored certificates, allow the verifier's 120-second regeneration limit per proof.

## General Lean theorem

PlaneReceiverPaletteRepair proves the equivalence between a global coloring that freezes the other classes and a coloring of the induced graph on the chosen classes, together with properness of the frozen edges. The repository checker on upstream `3b37e51e5b67b5f7ccace0365718ed6ad6ee5779` and pinned Lean 4.36.0 returned **ACCEPTED (check)**. It kernel-rechecked 1,715 constants with propext, Classical.choice and Quot.sound. The single-file source guard passed, and all 87 definition hashes plus the theorem hash matched the checker manifest. The theorem SHA-256 is `16c2d8cad73b312aaedce528da0d638ddb172de7a082b0b064cec238b9cac0dd`. The concrete numerical results above use finite certificate replay. [One-file fork comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-palette-repair).

## Reproduction

Run the census and coloring replay from the research checkout with the pinned CaDiCaL available. For the final command, use the stated upstream checkout and copy in the recorded Lean source and statement.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-62.json.gz 790f242d05d24a17648861342c4a429b51f27b0b632868216035260772e1f584 63 --pair 4 7 --pair 0 4 --fresh
python research/order3_case35_palette_repair.py --solver cadical
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverPaletteRepair.lean research/statements/PlaneReceiverPaletteRepair.txt check
```
