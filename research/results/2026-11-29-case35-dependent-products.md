# L-meta-2625 — sixth-AND dependent products over the remaining raw point pairs

Start at fork commit `36ba900521a1c89ecefd3b778069ff337ebe4b52`. The project snapshot generated at 11:25 KST on 29 November 2026 listed L-meta-2625 as a conjecture. The targeted standard desk returned no unit and no lease (“not open”). No lease was held, renewed or released. All 95 fork branches and four authored upstream PR states were checked. [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were accepted and merged without an actionable review.

## Circuit constraints and search

Use case 35 and the size-63 prefix from checkpoint 65. Exactly 19 AND gates read wire 32, there are ten ordinary AND gates in total, and the suffix has a budget of 19 OR gates. After OR(39,40), AND(7,41), AND(3,15), OR(12,42), fix the next OR to the selected raw point pair. Keep both independent and dependent choices for the sixth ordinary AND. An OR floor of at least 20 exceeds budget. The inherited rank archive had decompressed SHA-256 `b2a111922851ca50a99eb261f7c7330114ba2bb9e7e35ea60b14fdd920c36a70`.

The three directed searches each used four workers, an initial group width of four, and bisection for unsuccessful groups. In parallel we pooled the dependent products of the nine other raw point pairs. That pool had 1,715 pair/product occurrences, 1,467 distinct products and 758 maximal products, with decompressed digest `62a70a0ea453ee412addcd60ad277a55243cd7f01fd4137f54c9315bbf19f6f5`. Its grouped search used four workers and an initial width of eight. Discovery uses a more permissive common preload. Replay checks the integer witnesses and then checks coverage against the actual wires available to each pair. The separate pinned CaDiCaL 2.1.2 synthesis attempt on OR(0,8) used a 90-second limit, all positive rows, negative seeds 1 and 2, structural constraints and at least 19 guard reads. It returned **UNKNOWN** on 56 encoded rows, with no decoded candidate.

As a control, replaying only the three directed ledgers left 1,475 dependent pair/product occurrences across nine raw pairs, with 1,315 distinct dependent products. Adding the initial pooled ledger reduced these to 72 occurrences, 68 distinct products and 27 maximal products. The supplementary weighted search was launched on exactly those 27 maxima with a limit of 12 seconds per integer-programming objective and one HiGHS thread per worker.

## Checked numeric results

| Raw pair | Initially independent / dependent / distinct | Certificates at floor 20 / 21 | Distinct products remaining |
| --- | --- | --- | --- |
| OR(0,8) | 498 / 170 / 631 | 70 / 67 | 0 |
| OR(0,10) | 505 / 187 / 650 | 64 / 70 | 0 |
| OR(3,7) | 732 / 154 / 833 | 85 / 89 | 0 |

The census independently regenerated all selected layouts for the three named pairs. Initial directed frontiers for OR(0,10) and OR(3,7) were extracted from the same checkpoint-65 rank archive as OR(0,8).

For the nine-pair dependent union, the grouped ledger and the supplementary weighted ledger replayed with these exact histograms. Each weighted objective was limited to 12 seconds and one HiGHS thread. A candidate bound counted only after independent integer replay.

- case35-h19-dependent-union-66.jsonl.gz [(20, 230), (21, 105)]
- case35-h19-dependent-weighted-66.jsonl.gz [(20, 27)]

Final independent, dependent and distinct product counts for all surviving point pairs were verified by fresh enumeration.

| Pair | Independent | Dependent | Distinct |
| --- | ---: | ---: | ---: |
| (3, 11) | 489 | 0 | 489 |
| (3, 10) | 497 | 0 | 497 |
| (8, 10) | 535 | 0 | 535 |
| (7, 10) | 537 | 0 | 537 |
| (10, 11) | 540 | 0 | 540 |
| (7, 8) | 552 | 0 | 552 |
| (7, 11) | 560 | 0 | 560 |
| (8, 11) | 582 | 0 | 582 |
| (3, 8) | 705 | 0 | 705 |

Final coverage is **69/78 raw point pairs and 1,277/2,585 third-OR columns**, including 1,210 covered by earlier donors. The unrestricted size-63 question remains open.

- successor (3, 11) 489 0 489 250 e732eb706423f7e210f3d7a86783a05467cec45763c2ae896b0515f4e30f4595
- cumulative ranks 7733 a1aefe75d4373e33c73cda8213d8f8dde687bea800b0fee30b8bf1474631ea9c

The separate enumeration from the candidate rank archive found no surviving products from layouts in which the later variable OR reads the earlier variable OR (optionally through the guard). After replay, 4,997 independent pair/product combinations remain, counted within each raw pair. Checkpoint 65 had 9,498 pair/product combinations counting either type. This reduction covers the raw point-pair family of the fixed circuit prefix. Other third-OR columns and other circuit prefixes remain outside the conclusion.

## A verified graph-coloring reduction

Let two induced sides cover every edge of a graph, with their vertex intersection a clique. The graph admits a proper k-coloring exactly when each side admits one. The overlap may be smaller than k and the two local colorings can choose their labels independently. The two color maps on the overlap are injective. Extend the correspondence between their images to a permutation of the finite palette, relabel the right side, and use the left coloring on the intersection. Restriction gives the converse. The formal statement uses total color maps on the common vertex carrier with properness restricted to the corresponding edges.

A minimum-degree elimination-order probe on the three existing full-mask receiver quotients (layouts 87, 188 and 201) and the 83 open leaves of layout 188's four saved repair trees found no clique separator among the candidate later neighborhoods tested. Each candidate was tested against the unmodified graph for clique membership and disconnection. This probe neither proves there is no clique separator nor changes any coloring verdict. The general lemma certifies a split whenever an appropriate separator is exhibited.

The pinned Lean 4.36.0 project checker at upstream `e715626e1233fc09cc002168a396eab06cb7d408` returned **ACCEPTED (check)** on the recorded statement. The plain-source guard passed and the manifest source hashes were verified. [One-file fork commit](https://github.com/seankim96/pequalnp-proofs/commit/94545bc7a5459a53dec39a605a196ddef7ef7c70) · [Upstream comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-clique-separator).

## Reproduction

From the research checkout, the numeric replay is:

```sh
r=research/results
out=$(mktemp -d)
python research/order3_case35_h19_extend_census.py "$r/case35-h19-verified-ranks-65.json.gz" b2a111922851ca50a99eb261f7c7330114ba2bb9e7e35ea60b14fdd920c36a70 66 --pair 0 8 --pair 0 10 --pair 3 7 --extra-ledger "$r/case35-h19-dependent-union-66.jsonl.gz" --extra-ledger "$r/case35-h19-dependent-weighted-66.jsonl.gz" --fresh --write-to "$out"
python research/order3_case35_h19_dependency_census.py "$out/case35-h19-verified-ranks-66.json.gz" a1aefe75d4373e33c73cda8213d8f8dde687bea800b0fee30b8bf1474631ea9c --fresh
```

On the indicated upstream checkout, copy the one-file theorem and the recorded statement and run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverCliqueSeparator.lean research/statements/PlaneReceiverCliqueSeparator.txt check`.
