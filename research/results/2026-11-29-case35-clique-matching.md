# L-meta-2625 — OR(3,4) and matching between receiver cliques

Starting checkpoint: `7d75f6da18f167874e7a43b1a6bdf906062684ef` on the seankim96 research branch. The 09:31 KST map on 29 November 2026 listed the unrestricted 63-gate question as a conjecture. The targeted standard desk returned no lease (“not open”). No lease was renewed or released. At the start we checked 93 fork branches and four closed upstream PRs. [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were both accepted and merged with no actionable review.

## Size-63 prefix exclusion

Fix case 35 with exactly 19 AND gates reading wire 32, ten ordinary AND gates, and a suffix OR budget of 19. Continue through AND(7,41), AND(3,15), OR(12,42), OR(3,4). Allow independent and dependent pairs of OR operands for the sixth ordinary AND. The inherited frontier contained 568 independent and 203 dependent products, 723 distinct and 311 maximal, with decompressed SHA-256 `b9c2ac3e2dc25b86f8bec536d7af47f2426c780f12da63a2f749e32d10395b14`.

Four workers processed groups of up to four, bisecting unsuccessful groups. Replay of 164 group certificates found 99 OR floors of 20 and 65 of 21. This left 26 independent and 12 dependent products, 38 distinct and six maximal, with digest `5fbbe8913682c0047ba34f8464964e4dea6fba20a0706bc1bb393ddbaccdeb4c`. Weighted search used a 12-second limit and one HiGHS thread per objective. All six maximal products received a verified floor of 20. Fresh enumeration checked 3,692,403 independent and 343,356 dependent pairs and returned the empty frontier (digest `ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544`). The separate 90-second direct pinned CaDiCaL query, using all positives, negative seeds 1 and 2, and at least 19 guard reads, returned **UNKNOWN** with 56 rows and no decoded candidates.

Cumulative coverage is **63/78 raw pairs and 1,271/2,585 columns**. The 6,375 verified rank records have decompressed digest `bb2eaff7dccc33da666668f63529e80075d3f8ca37aabd516048e9112ea8ea73`. The next raw pair is **OR(0,7)** with 782 independent and 189 dependent products, 918 distinct and 427 maximal. Its freshly regenerated digest is `955a7ce4f2634dbce844dd1e47b79f77a20cf7c80693193d8fdeda716b9b7a74`.

## Matching two full cliques

In a proper k-coloring, every k-clique uses each label once. Equal colors on two k-cliques define a permutation along pairs of nonadjacent vertices and fix their overlap. Thus an impossible matching refutes a coloring. A pair required by every matching can be identified. A pair absent from every matching must receive different colors. Each step is replayed by checking the two cliques in the current graph, then testing perfect matching with the indicated edge removed or required. The independent verifier uses augmenting paths. It also checks obstruction cliques and ordered unit-propagation refutations on the strengthened graph. Corruption tests rejected false forced equality, false forced inequality, a false matching obstruction and a branch tree missing a color option.

The general permutation statement passed the pinned Lean 4.36.0 project checker against upstream `18fbbed27d04962c786bb4552fc831f55a766c8f` with **ACCEPTED (check)**. The kernel rechecked 1,715 constants using propext, Classical.choice and Quot.sound. The source guard passed, and 87 definition hashes plus the theorem hash matched the manifest. The source SHA-256 is `4608680067fbbbf0b8e1b32d7d289b641a32978550057d21790a7538712e1335`. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-clique-matching).

## Concrete coloring repair cases

Use the same three original 468-row graphs and starting partitions as checkpoint 63 on the separate OR(1,10) prefix. A mask specifies which classes may exchange vertices, with all other classes fixed exactly. Excluding a mask excludes every subset. Every candidate 13-coloring with the indicated intact classes would yield a proper coloring on the free classes. In each full-mask query all thirteen classes were free.


| Fifth-receiver layout | Remaining masks before → after (of 8,192) | Minimum number of starting classes a proper 13-coloring must change, before → after |
| --- | --- | --- |
| 87 | 384 → 304 | 8 → 9 |
| 188 | 22 → 9 | 9 → 11 |
| 201 | 75 → 31 | 9 → 11 |

These are necessary changes to the particular starting partition, up to arbitrary global renaming of the colors. Each projection still has chromatic number in [13,14]. Among all 240 projections, 179 are known to have chromatic number 13, 58 have chromatic number 14 and these three remain open. Summed over the three partitions, 137 previously unresolved masks were excluded.

For layout 188 the last nine-class mask 0x7eb was independently excluded by a complete tree with four matching obstructions and four checked RUP leaves. For layout 201 the last ten-class mask 0xfbb was excluded by a second complete tree with four matching obstructions and four RUP leaves. The nine surviving masks for 188 are 0x7ff, 0xffb, 0x17fb, 0x1ff9, 0xfff, 0x17ff, 0x1ffb, 0x1ffd and 0x1fff. Resume from the unresolved leaves of a saved tree, or consider a new mask. With all 13 classes free in layout 188, the saved depth-four tree eliminated four branches; ten leaves remain UNKNOWN. No full-mask query produced a proper 13-coloring or a refutation.

Search gave each full-mask clique-matching pass 16 seconds, and 16 seconds to the first nine-class case for 188. Other first-pass masks received 2.5 seconds; the additional masks for 87 and 201 received 1.2 seconds each. Contraction samples and time-bounded searches merely propose witnesses. An independent matching algorithm checked all retained forced or forbidden pairs in the order used. Between the three layouts the primary ledgers include 12,255 forced identifications. Follow-up CNFs pinned a verified full clique and required all colors on up to 120 checked full cliques. Each received five seconds, or 25 seconds for a full mask or the nine-class target of 188, with an 80 MiB raw proof cap. Across those queries 93 unit-propagation refutations were checked. Timeouts and proof-size cutoffs without a checked refutation remain UNKNOWN. The full-mask direct graph queries reached the proof-size cap.

The branch trees split on every possible match of a row to a full clique. Each child identifies that row with its candidate. The verifier tests that the tree includes every candidate, the identification is allowed, and any stored terminal obstruction or refutation follows. Dedicated tree discovery used 450 ms of matching propagation per node. The nine-class tree used depth three, a 150-second tree budget and up to 12 seconds per SAT leaf (55 MiB raw proof limit). The unrestricted tree for 188 used depth four, 150 seconds and up to eight seconds per leaf (65 MiB). On the other eleven- or twelve-class masks for 188 the depth-four budget was 52 seconds per tree, five seconds and 55 MiB per SAT leaf. The ten-class case for 201 received 95 seconds per tree and twelve seconds per SAT leaf. The remaining leaf of the first 0x7ff tree was split a further three levels with a 75-second budget and ten seconds per SAT leaf. The final 0x7ff tree has 14 checked RUP leaves, four matching obstructions and two UNKNOWN leaves. All tree results concern their exact recorded masks.

## Replay

For the numeric checks, run these from the research checkout with the project's pinned CaDiCaL available. Large omitted RUP byte streams are regenerated, matched by SHA-256 and checked clause by clause. For the Lean checker command, copy the theorem file and its recorded statement into the indicated upstream checkout.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-63.json.gz de2b4d9357ecf7f913e1665fbf8eee41459eda06f2549ad284ae18f977f383b6 64 --pair 3 4 --fresh
python research/order3_case35_clique_matching.py --solver cadical
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverCliqueMatching.lean research/statements/PlaneReceiverCliqueMatching.txt check
```
