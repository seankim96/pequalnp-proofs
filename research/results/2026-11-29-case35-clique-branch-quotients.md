# L-meta-2625 — raw point-pair exclusions and exhaustive clique identifications

The 10:22 KST public map on 29 November 2026 listed the unrestricted size-63 problem as a conjecture. The standard desk returned no lease for L-meta-2625 (“not open”). The session held, renewed and released zero leases. The fork had 94 branches at the start. The research parent is `5f31771055416bb06d0d5bb82754b015a50ec1da`. All four upstream PRs by seankim96 were closed. [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) had checker acceptance, merge timestamps and no actionable reviews.

## Size-63 case 35

Keep the fixed prefix and all side conditions from checkpoint 64. Exactly 19 AND gates read wire 32 and there are ten ordinary AND gates in total. The suffix has at most 19 OR gates. After OR(39,40), AND(7,41), AND(3,15) and OR(12,42), fix the next gate to the indicated raw pair. Both independent and dependent choices of OR operands for the sixth ordinary AND are included. A replayed floor of 20 or greater excludes the supplied products under these restrictions.

| Next gate | Starting products (independent / dependent / distinct / maximal) | Group certificates by floor | Fresh independent / dependent pairs |
| --- | --- | --- | --- |
| OR(0,7) | 782 / 189 / 918 / 427 | 47 at 20 and 71 at 21 | 3,670,695 / 341,656 |
| OR(0,3) | 686 / 217 / 861 / 353 | 36 at 20 and 85 at 21 | 3,667,986 / 341,485 |
| OR(0,11) | 590 / 162 / 712 / 339 | 82 at 20 and 67 at 21 | 3,686,970 / 342,891 |

The directed search used four workers and grouped up to four maximal products at a time, bisecting an unsuccessful group. All 388 certificates were independently replayed. The grouped pass emptied all three frontiers, so zero weighted MILP objectives were needed. The separate direct synthesis query used pinned CaDiCaL 2.1.2, a 90-second wall limit **per pair**, all 52 positive examples, negative seeds 1 and 2, structural budgets, and at least 19 reads of the guard. Each query returned **UNKNOWN** on its 56 encoded rows, with zero decoded candidates. Those runs supplied no exclusion witnesses.

## Shared bounds across raw point pairs

After the OR(0,7) exclusion, set aside OR(0,3) while that pair was being tested directly. Pool the remaining 12,154 distinct candidate products from the other thirteen raw point pairs. Products agreeing on all 52 positive flags form 4,942 groups. Make one permissive column per group by intersecting its required negative bits, allowing the optional guard separately on each product. Try the 180 largest groups (2,646 distinct products), using four discovery workers, one grouped attempt per group and no weighted MILP fallback. Of these, 163 produced candidate witnesses, 43 with floor 20 and 120 with floor 21. Only replayed integer witnesses enter the census. A group without a witness contributes no rank.

After applying just the three pair-specific ledgers, the twelve open pairs had 11,829 entries when distinct products are counted separately within each pair. The shared ledgers reduced that count to 9,498, eliminating 2,331 further pair/product combinations. The all-pairs impact check reconstructed the independent and dependent layouts for each of the twelve pairs from their definitions, compared the complete serialized frontiers, and required the new sets to be subsets of the previous sets.

| Raw point pair | Distinct products before shared witnesses | After | Maximal after |
| --- | ---: | ---: | ---: |
| OR(0, 8) | 731 | 631 | 304 |
| OR(0, 10) | 762 | 650 | 328 |
| OR(3, 7) | 1006 | 833 | 403 |
| OR(3, 8) | 1087 | 1053 | 365 |
| OR(3, 10) | 1115 | 788 | 350 |
| OR(3, 11) | 1006 | 761 | 385 |
| OR(7, 8) | 960 | 841 | 443 |
| OR(7, 10) | 969 | 817 | 442 |
| OR(7, 11) | 952 | 808 | 436 |
| OR(8, 10) | 1161 | 801 | 381 |
| OR(8, 11) | 1107 | 775 | 416 |
| OR(10, 11) | 973 | 740 | 403 |

Final verified coverage is **66/78 raw point pairs and 1,274/2,585 distinct third-OR columns**, including 1,210 covered by earlier donors. The unrestricted size-63 question remains open. The 6,926 cumulative rank entries have decompressed SHA-256 `b2a111922851ca50a99eb261f7c7330114ba2bb9e7e35ea60b14fdd920c36a70`. Resume on **OR(0, 8)** at 498 independent, 170 dependent, 631 distinct and 304 maximal products. The freshly enumerated frontier digest is `c7b8a457aae4ee116d449b96f1d28c278dbc85a130d63b2ac0c79fe9e011d44e`.

## Colorability of the clique quotients

Let a graph contain a k-clique, and choose a vertex v. A proper k-coloring exists if and only if at least one of the following quotient graphs has a proper k-coloring. Choose a clique vertex with no edge in either direction to v, identify v with it and take the image of every edge under that map, retaining loops. In the forward direction the colors on the clique exhaust the palette, so v has the color of a specific clique vertex. Its coloring descends through that identification. In the reverse direction composing a quotient coloring with the identification colors every original edge. This justifies exhaustive branching on all compatible clique vertices, including the branches represented by the computational trees below.

The standalone theorem `PEqualNP.Research.PlaneReceiverCliqueBranchQuotient` received **ACCEPTED (check)** on the repository's pinned Lean 4.36.0 and checker at upstream `90741046386a5d4321de8c9f9c3e7b897edab400`. The kernel rechecked 1,715 constants using propext, Quot.sound and Classical.choice. The source guard passed. All 87 definitions-module hashes and the theorem module hash matched the manifest. The source SHA-256 was `03a5982f0d076a5cbfb4f4c23ea8662b0adcfde5051225e866778642b1da57ef`. [Verified one-file fork commit](https://github.com/seankim96/pequalnp-proofs/commit/a98fcba0b27918d0b7e04efd0d82b7de4ac3ce9e) · [Upstream comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-clique-branch-quotient).

## Four layout-188 repair trees

On the separate OR(1,10) prefix, retain the original 468-row graph, starting partition and mask definitions from checkpoint 64. In each selected mask only the eleven indicated original color classes may exchange vertices. Starting with the previously saved matching steps and search trees, expand unknown leaves by up to three further levels. The search budget was 160 seconds per tree, with 450 milliseconds of matching discovery per node, up to 18 seconds per CaDiCaL query and a 100 MiB raw proof limit. Running queries could finish shortly after the tree deadline. Every reported refutation was regenerated with the pinned CaDiCaL, matched by digest and independently checked by unit propagation. For MATCH leaves the checker verified the clique or perfect-matching obstruction. Larger open-leaf counts reflect a finer split.

| Mask | Matching obstructions before → after | Checked RUP leaves before → after | Open leaves before → after |
| --- | --- | --- | --- |
| 0x7ff | 4 → 4 | 14 → 16 | 2 → 11 |
| 0xffb | 0 → 1 | 0 → 0 | 12 → 24 |
| 0x17fb | 0 → 1 | 0 → 0 | 12 → 24 |
| 0x1ff9 | 0 → 4 | 0 → 0 | 12 → 24 |

All four masks remain **UNKNOWN** as complete coloring queries. The nine surviving masks of layout 188 and the chromatic interval [13,14] from checkpoint 64 still apply. A separate small-neighborhood coloring probe on masks 0x7ff and 0x1fff found no new implications under a 180-node enumeration cap per restriction. No conclusion was drawn from that search.

## Reproduction

Run the numeric commands from the research checkout with the pinned CaDiCaL executable on PATH. A fresh temporary output directory avoids replacing prior archives. The starting rank digest identifies decompressed bytes.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
out=$(mktemp -d)
python research/order3_case35_h19_extend_census.py "$r/case35-h19-verified-ranks-64.json.gz" bb2eaff7dccc33da666668f63529e80075d3f8ca37aabd516048e9112ea8ea73 65 --pair 0 7 --pair 0 3 --pair 0 11 --extra-ledger "$r/case35-h19-shared-positive-groups-65.jsonl.gz" --fresh --write-to "$out"
python research/order3_case35_clique_branch_replay.py --solver cadical
```

To repeat discovery of the shared witnesses, first run the census command above with just `--pair 0 7` and without `--extra-ledger`. That writes the intermediate archive with digest `740de469aacacdc7b07fa2bc7679eda709d64b42723f4c2de2f25452b909874f`. Use this archive as the input to the discovery command.

```sh
python research/order3_case35_h19_common_preloads.py "$out/case35-h19-verified-ranks-65.json.gz" 740de469aacacdc7b07fa2bc7679eda709d64b42723f4c2de2f25452b909874f "$out/shared.jsonl.gz" --exclude-pair 0 3 --groups 180
```

To repeat the formal check, use upstream `90741046386a5d4321de8c9f9c3e7b897edab400` with its pinned build environment, the one-file fork contribution and the recorded statement:

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverCliqueBranchQuotient.lean research/statements/PlaneReceiverCliqueBranchQuotient.txt check
```
