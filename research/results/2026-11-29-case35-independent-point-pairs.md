# Case 35, raw point pairs (3,11) and (3,10)

**L-meta-2625, session 67.** Start at research commit `ac9929f636b05928f1cf3b532b1aa26e1ef19e34`. The 2026-11-29 12:23 KST status snapshot listed the unrestricted problem as a conjecture. The standard desk returned no lease for the requested unit (“not open”). No lease required a heartbeat or release. The fork had 96 branches at intake and all four authored upstream PRs were closed. [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were merged after acceptance and had no pending review requests identified.

## Fixed circuit family

Use case 35 on the 52 positive and 468 negative rows. Read the gates in order after the two-gate prefix:

```text
AND(15,27) AND(17,26) AND(13,26) AND(13,27) OR(2,6) AND(1,24)
AND(15,32) AND(25,32) AND(0,17) AND(0,23) AND(0,25) OR(17,19)
OR(20,24) OR(39,40) AND(7,41) AND(3,15) OR(12,42) OR(i,j)
```

In the inherited high-guard branch exactly 19 AND gates read wire 32, ten ordinary AND gates are available in total, and at most 19 OR gates are available in the suffix. The prior census had excluded all dependent layouts among raw point pairs. For each directed search we started from the full independent frontier at checkpoint 66, before applying the other pair's new witnesses. The candidate counts were 489 for (3,11) and 497 for (3,10), with 250 and 219 maximal products respectively. The latter input had decompressed SHA-256 `d5be1b2302b429c069039872f2d0c2925f43051150098a25439ea95fb2cddcf8`.

Discovery used four workers, initial groups of four and bisection. Integer replay validates the clique/packing witnesses and checks coverage using the actual pair's available wires. A replayed OR floor of 20 or more exceeds the available 19 gates. Supplementary weighted discovery used at most 12 seconds per objective, one HiGHS thread per worker. Across (3,10), optimizer status counts were {0: 12, 2: 36}. Timed-out optimization calls alone give UNKNOWN. Only replayed witnesses enter the archive. No weighted optimization was needed for (3,11). The pinned CaDiCaL 2.1.2 direct synthesis attempt on (3,11) used all positives, negative seeds 1 and 2, the prefix constraints and at least 19 guard reads. It returned **UNKNOWN** at the 90-second limit on 56 encoded rows with zero decoded candidates.

## Exact replay and successor

```text
(3, 11) grouped [(20, 85), (21, 62)]
(3, 11) weighted []
(3, 10) grouped [(20, 71), (21, 57)]
(3, 10) weighted [(20, 12)]
closed 71 of 78; columns / previous donors / covered (2585, 1210, 1279)
successor (8, 10) 463 0 463 228 dec11dd9e4852b87cae23671b427e88653481de77ed6c201292a420effb0e768
cumulative ranks 8020 b04b6d1baf7baffb263bdce9e9884ef89b5af9c8a8e6319a04f7f758378f3419
```

The two directed frontiers were freshly enumerated when replaying the combined ledger. A separate enumeration regenerated every remaining raw point-pair frontier. The number of surviving pair/product occurrences fell from 4,997 to **3,731**. Products are counted within their raw pair. These figures apply only to the fixed family above.

| Surviving pair | Independent products |
| --- | ---: |
| (8,10) | 463 |
| (10,11) | 484 |
| (8,11) | 518 |
| (7,10) | 537 |
| (7,8) | 552 |
| (7,11) | 560 |
| (3,8) | 617 |

## List-coloring reduction

Pin the 13 distinct colors on a verified 13-clique of each full-mask receiver quotient. This removes 13 rows and restricts the lists at their neighbors. If a nonempty set of allowed colors at a remaining vertex has fewer potential blocking neighbors than colors, every proper coloring of the smaller graph extends over that vertex. A neighbor uses a single color. Taking the deletions in reverse order therefore restores every deleted vertex. The general Lean theorem proves the same extension under the weaker assumption that no injection of all allowed colors into eligible neighbors exists.

| Receiver layout | Quotient rows | Additional deletions | Residual rows | CNF variables | Clauses | 90-second CaDiCaL |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 87 | 246 | 3 | 230 | 2,479 | 44,062 | UNKNOWN |
| 188 | 252 | 2 | 237 | 2,679 | 54,347 | UNKNOWN |
| 201 | 250 | 3 | 234 | 2,622 | 53,656 | UNKNOWN |

The three saved certificates check against the reconstructed quotients. All eight deletion witnesses use a singleton set of colors. The reduction preserves 13-colorability in both directions. The three direct SAT probes used the pinned binary with a separate 90-second wall limit each. No chromatic number was settled by these probes.

Lean 4.36.0 and the checker at upstream `ebe8ef8103fcfbda81473c4af0f1c93c553e83f9` returned **ACCEPTED (check)** on the recorded statement. The plain-source guard and manifest hashes were checked. [One-file fork commit](https://github.com/seankim96/pequalnp-proofs/commit/1bfe72757b53dc34988a565db3e0ce8fefce4913) · [Compare with upstream](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-matching-extension). The unrestricted 63-gate circuit question remains open.

## Replay

From the research checkout, with its normal scientific Python environment:

```sh
r=research/results
out=$(mktemp -d)
python research/order3_case35_h19_extend_census.py "$r/case35-h19-verified-ranks-66.json.gz" a1aefe75d4373e33c73cda8213d8f8dde687bea800b0fee30b8bf1474631ea9c 67 --pair 3 11 --pair 3 10 --fresh --write-to "$out"
python research/order3_case35_h19_dependency_census.py "$out/case35-h19-verified-ranks-67.json.gz" b04b6d1baf7baffb263bdce9e9884ef89b5af9c8a8e6319a04f7f758378f3419 --fresh --include-independent
python research/order3_case35_receiver_list_core.py "$r/case35-fifth-receiver-list-cores-67.json" --dimacs "$out"
```

The exported CNFs are named `receiver-87.cnf`, `receiver-188.cnf` and `receiver-201.cnf`. To repeat an individual SAT probe use `timeout 90 cadical -q <file.cnf>` with the toolchain's CaDiCaL. On the indicated upstream checkout, copy the theorem and its recorded statement into their respective paths and run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverMatchingExtension.lean research/statements/PlaneReceiverMatchingExtension.txt check`.
