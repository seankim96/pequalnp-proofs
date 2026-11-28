# L-meta-2625, case 35 after OR(1,10)

Parent research commit `57344acf9280105e97365f23171c7a6d17553df4`. The project snapshot at 04:18 KST on 2026-11-29 marked the unrestricted size-63 search as a conjecture. The targeted standard desk returned no lease (“not open”). No heartbeat, release or upstream submission was due. All four authored upstream PRs were closed. The intake checker accepted [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170); both were merged and had no outstanding changes. The pre-run fork listed 86 branches.

## Residual color capacity after two further AND receivers

Use the 17-gate signature on all 52 positive flags, and the 468 distinct negative tests (624 orbit addresses). Begin with the conflict condition of the parent checkpoint through AND(3,15) and choose OR(12,42), then OR(1,10). The first three additional receivers use the OR pairs (12,22)/(10,22), (4,11)/(8,11), and (4,5)/(10,12). Rechecking the parent clique and partition gives exactly 25 colors for this starting graph. The replacement of the third ordinary OR changes the physical wire inventory; the positive-witness base graph uses the same 17-gate signature.

Each further receiver chooses an OR column from the available wires (allowing the guard-32 mask on either OR input), chooses its mate independently or by reading the first OR, then takes their AND. A conflict disappears when both operand bits differ between its two negative endpoints. A dominance-escaping layout is one whose product cannot be replaced under the existing dominance test by an operand or its guard mask. Residual color labels are unrestricted.

| Additional receiver | Free pair | Physical pair | Dominance-escaping physical pair | Attaining useful pair |
|---|---:|---:|---:|---|
| Fourth after the fixed three | 13 | 16 | 16 | OR(14,18) and OR(8,9) |
| Fifth, after that fourth pair | 8 | 12 | 13 | OR(2,16) and OR(3,15) |

The free optimum for one pair on a graph of chromatic number C is ceil(C/2). A residual label and one operand bit together color the parent, while a binary split of an optimal parent coloring realizes the upper bound. Thus the fourth useful physical receiver reduces the required residual width from five bits to four. The fifth cannot reduce it to three bits even when repeated or dominated physical operands are allowed.

For the fourth receiver there were 4,078 first columns and 3,143 negative-row splits, 8,317,081 unordered independent layouts and 625,267 dependent layouts (separate enumerations). A catalog of 77 checked 16-cliques certifies the floor for every first operand and arbitrary mate: one clique is constant on the first operand and therefore survives. A 72-clique catalog at threshold 17 leaves two first columns and exactly one dominance-escaping layout at 16 colors. It is independent. An explicit 16-coloring establishes feasibility.

For the fifth receiver the corresponding counts were 4,611 columns, 3,607 splits, 10,632,966 independent and 751,424 dependent layouts. The 38-clique catalog at threshold 12 covers every first operand. Repeating OR(16,20) attains 12. A further catalog of 33 checked 13-cliques leaves only that first operand below threshold 13, and no dominance-escaping completion. The independent attaining useful pair has a 13-clique and a matching 13-coloring.

Clique discovery used greedy search and up to one second of targeted clique search per difficult split. Catalog compression used single set-cover MILPs with a 30-second budget per threshold; both original and compressed coverage were compared. Coloring witnesses for the fourth receiver, fifth receiver, and repeated fifth operand were found by CaDiCaL with limits of six, four, and ten seconds respectively. The replay checks the integer witnesses directly. The global physical optima and uniqueness calculation are finite computational results. The following two Lean files prove exact color counts for their specified layouts.

- [Fourth receiver, one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-fourth-receiver-sixteen). Source SHA-256 `34e9608df59d0447bda5a824b9363d3fe1dac24fa97ae923531f08ab301b581a`.
- [Fifth receiver, one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-fifth-receiver-thirteen). Source SHA-256 `e7dba78c3b18149997d8519e116a3a855d00fc48f3d0d25c166391af5bc35981`.

Both research statements received **ACCEPTED (check)** with the project checker and pinned Lean 4.36.0 at upstream `82e0e7218e873e77bdd945a5fd8788b89ff9deb0`. Each kernel run rechecked 2,028 constants using propext, Quot.sound and Classical.choice. Both source hashes and all 87 pinned definition hashes matched the respective manifests, and the plain-source guard passed.

### Cost of preparing operands

When either operand is an existing wire or its guard mask, a fiber-clique certificate forces at least **20** residual colors for the fourth receiver and **14** for the fifth, even if the mate is unrestricted. Repeating wire 26 and wire 2, respectively, attains those floors in the residual graph model; both 4-second coloring queries returned SAT. Consequently a dominance-escaping receiver needs two preparatory ORs to attain 16 or 13 in the respective stages. With at most one new OR, either an operand is already available, or both are the new OR or its guard mask and their product is dominated.

## Circuit prefix and synthesis

The circuit exclusion fixes 63 gates and exactly 19 AND gates reading wire 32. The suffix budget is ten ordinary ANDs and nineteen ORs. Keep the case-35 prefix through AND(7,41), then AND(3,15), OR(12,42), OR(1,10), and the two OR inputs of the sixth ordinary AND under the independent/dependent rules. Parent frontier digest `4fdaba1b10b5d61ece2595731a0ff1745344544e3163a8e1924c710fe0eac8d1`: 766 independent products, 164 dependent, 866 distinct, 334 maximal.

The separate direct synthesis query imposed at least 19 ANDs reading the guard. It encoded 56 rows and used a 90-second CaDiCaL budget. Its verdict was **UNKNOWN** with zero decoded candidates.

Independent replay validated 193 grouped OR-floor certificates (125 at floor 20 and 68 at floor 21). This left 10 distinct products of which 8 were maximal. Eight further weighted certificates all replayed at floor 20. Group discovery used four workers with groups of four, bisecting unsuccessful groups; weighted discovery used single-thread HiGHS with 12 seconds per objective. All floors exceed the available 19 ORs. A fresh enumeration of 3,684,255 independent and 342,772 dependent layouts reproduced the empty frontier for OR(1,10).

Cumulative coverage is 57/78 raw pairs and 1,265/2,585 third columns. The archive contains 5,254 rank records; decompressed SHA-256 `18113ed9e80bdf7fd384bf52f1648d94b728cbc6322fea96c978081663f9c947`. The next frontier is **OR(4,10)** with 828 independent and 239 dependent products, 1,012 distinct and 490 maximal, digest `5750bf6180f49b25cd22dea1d5318a7b1614b2c08f3830557d3d9b6ac26b8a7e`. The unrestricted 63-gate question remains open.

## Remaining fifth-receiver classifications

At threshold 14, 84 checked fiber cliques leave 23 first columns. There are 239 independent and 4 dependent dominance-escaping layouts left to inspect, with 240 distinct residual graphs after swapping or complementing operands. A six-second CaDiCaL query for each graph found 146 SAT colorings. All replayed at 13 colors. Of the rest, 83 queries timed out (UNKNOWN) and 11 returned UNSAT without a saved refutation. All 94 remain open in the certificate ledger. They do not affect either minimum above. Trying the 146 partitions on other surviving graphs yielded no additional colorings. Including layout multiplicities, at least 145 independent and 3 dependent layouts achieve 13 colors. Future runs can target the 94 unresolved projections using the two negative-row masks and retained clique/color bounds in `case35-h19-1-10-fifth-13-palette-59.json.gz`.

## Reproduction

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_fourth_fifth_receivers.py
python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-58.json.gz 196261c7290cba0f76df0fac93a7e3573a4b640411920d58e82a1ec377ec0daf 59 --pair 1 10 --fresh --write-to /tmp
for n in PlaneFourthReceiverSixteen PlaneFifthReceiverThirteen; do
  node tools/check-lean.mjs "lean/PEqualNP/Research/$n.lean" "research/statements/$n.txt" check
done
```
