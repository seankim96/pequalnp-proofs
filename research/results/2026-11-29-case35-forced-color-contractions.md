# L-meta-2625 — OR(4,11) and forced color contractions

Continues fork checkpoint `cb568215beff7745ac2eb74d96bb662d426a2395`. On 29 November 2026 the project snapshot at 06:27 KST listed the unrestricted 63-gate question as a conjecture. The targeted standard desk request returned no lease (“not open”). No lease was renewed or released. The account had four closed upstream PRs and 89 fork branches. Intake had accepted and merged [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170), with no outstanding review requests in either. The one-file research lemma is available on the fork.

## Size-63 circuit exclusion

Fix case 35 with exactly 19 AND gates reading wire 32, ten ordinary ANDs and a suffix OR budget of 19. Use the previous prefix through AND(7,41), then AND(3,15), OR(12,42), OR(4,11), and the independent or dependent OR operands for the sixth ordinary AND. The starting frontier had 851 independent products and 213 dependent products, 1,013 distinct, including 472 maximal. Source SHA-256 (decompressed) `6947318ef859b9056393d5400e2d09d37fcbdbbb5cfdd9f1896a559f2916e7bb`.

Group discovery used four workers and groups of four, with unsuccessful groups bisected. Certificate replay found 162 OR floors of 20 and 46 of 21. This left eight dependent products and zero independent products. The four maximal products each received a weighted floor of 20, with a 12-second single-thread HiGHS budget per objective. All floors exceed 19. Fresh enumeration of 3,711,450 independent and 344,823 dependent pairs reproduced the empty frontier. The separate 90-second direct CaDiCaL synthesis query, requiring at least 19 guard reads, encoded 56 test rows and returned **UNKNOWN** with zero decoded circuits.

The cumulative ledger covers 59 of the 78 raw pairs and 1,267 of the 2,585 columns. The 5,686 rank records have decompressed SHA-256 `d0cd4616666fdc279eb56cfe3af40e1b0ab72d57e4b5b30ffd82cdcd7efd1b0f`. The next case is **OR(4,8)** with 830 independent and 216 dependent products, 991 distinct and 438 maximal. Fresh enumeration verified the frontier digest `d9fbb31d6d9fb7d434f76709e156e56152b113aaba5a2a1590fb3ba676823e65`.

## Fifth-receiver classification on the separate OR(1,10) prefix

Use the same four physical receivers and the 240 projections in the parent ledger. Previously 166 projections attained 13 colors, 31 required 14, and 43 were unresolved. Every unresolved graph already had an explicit 14-color partition. The inherited 13-color floor applies to the dominance-escaping layouts in this census.

In any proper 13-coloring, two vertices adjacent to every member of a common 12-clique have the same color. Identifying them and taking the union of their neighborhoods preserves 13-colorability. A 14-clique appearing after such contractions rules out a 13-coloring of the original graph. For a branching certificate, a vertex outside a 13-clique must have the color of one of its nonneighbors in that clique. The verifier checks every one of those alternatives, including the graph obtained by the indicated identification. Upper bounds are checked by coloring the original 468 negative rows.

Of 43 unresolved projections, 40 acquired exact chromatic numbers. There are 13 new 13-color partitions and 27 new exclusions at 13. The exclusion certificates comprise 20 explicit quotient 14-cliques, 1 complete case tree, and 6 RUP refutations. Replay verified 532 preliminary contractions. Removing one child of the case tree and reducing one obstruction clique to thirteen vertices both caused verification to fail as expected.

Across all 240 projections, 179 have exact chromatic number 13, 58 have exact chromatic number 14, and 3 lie between 13 and 14. Outstanding indices: [87, 188, 201]. Among the 239 independent candidate layouts, 178 attain 13, 58 require 14, and 3 are open. All 4 dependent candidates attain 13. The 84-clique catalog from the parent census excludes 13 for all other dominance-escaping layouts. The high-level counts for independent and dependent layouts refer to their separate enumerations.

For the last three indices (87, 188 and 201), additional anchor portfolios used up to ten 14-second trials and restricted-core portfolios up to twelve 16-second trials. A partial-coloring repair allowed 75 seconds per index with two seconds per restricted SAT query. Fractional-color search allowed 110 seconds per index, five seconds per LP. Restricted queries that fail to find an extension do not rule out an unrestricted coloring.

The initial pass folded dominated rows, sought 14-cliques and greedily contracted vertices with a common 12-clique, with up to 90 contractions. The first CaDiCaL query allowed 12 seconds per unresolved quotient. A second bounded clique search allowed 18 seconds per graph followed by an 18-second coloring query. A six-second tabu search and a depth-five branching search (14 seconds) tried the harder quotients. Two SAT encodings used full palettes on certified 13-cliques. One used vertex/color variables with nonneighbor clauses and a 24-second query. The other used pairwise color-equality variables with transitivity and a 32-second query. Both used a 48 MiB textual proof limit. Portfolio queries changed the anchor clique and used 8 or 14 seconds per trial. A reduced-core attempt used up to twelve 16-second queries. Proof-producing reruns allowed 20 seconds (or 45 seconds and 256 MiB for the reduced cores). Large trimmed refutations are regenerated by the pinned CaDiCaL, matched by SHA-256, and checked by ordered unit propagation. The verification timeout for regeneration is 120 seconds. A proof-size cutoff, including exit -25, contributes no negative verdict. Timeouts remain UNKNOWN.

**Lean verdict.** The general forced-color quotient equivalence was accepted against upstream `5c8aa96b0922eafbcafb04929440bdbf83686531` with Lean 4.36.0. The checker kernel rechecked 1,716 constants, using propext, Quot.sound and Classical.choice. The plain-source guard passed, and the theorem source and 87 definition hashes matched the manifest. Source SHA-256: `20caa540b0181bab1f4bb0b12447ccf0fe602685c1ec5f8fdbb2d27064ccec29`. The per-instance results above were checked by finite certificate replay. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-forced-color-quotient).

## Reproduction

Use the pinned Lean toolchain and its CaDiCaL. The first Python command uses the previous run's verified palette ledger; the second checks the new finite certificates. The circuit census verifies the new grouped and weighted records and regenerates the closed and successor frontiers from scratch. For the Lean checker, use the recorded statement from the research tree and place the theorem at the indicated path in the pinned upstream checkout.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_fifth_palette_refinement.py --solver cadical
python research/order3_case35_forced_colors.py --solver cadical
python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-60.json.gz f94939c7c3d15bfcd241fa3ebeca93c26cc1a3b34b1737017a1df2a1c63a1e51 61 --pair 4 11 --fresh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverForcedQuotient.lean research/statements/PlaneReceiverForcedQuotient.txt check
```

These exclusions concern the specified prefix and receiver graphs. The unrestricted 63-gate lower bound is open.
