# L-meta-2625, case 35 after OR(1,3)

Research parent `9593f1c324c64f15e19448fca3c636436ea122f5`. On November 29 at 03:37 KST the latest project snapshot still marked L-meta-2625 as a conjecture. The targeted standard desk returned no lease, with the reason “not open”. No heartbeat, release, or upstream PR was due. The fork had 84 branches before this run. All four authored upstream PRs were closed. [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were accepted by the intake checker and merged, with no review changes requested.

## Exclusion in the 19-guard-read family

Keep the fixed case-35 prefix through AND(7,41). Fix exactly 19 AND gates reading wire 32, a suffix budget of ten ordinary ANDs and nineteen ORs, and the ordinary gates AND(3,15), OR(12,42), OR(1,3). The next two ORs supply a sixth ordinary AND. A dependent second OR may use the first OR; either input may be guard-masked as in the parent enumerator.

The parent frontier had 702 independent and 238 dependent products, 895 distinct products and 333 maximal representatives. Four workers tried groups of four, splitting unsuccessful groups in half. Independent replay validated all 157 OR-floor certificates: 68 have floor 20 and 89 have floor 21. No product remained, so the weighted MILP stage had zero objectives. Fresh enumeration of 3,665,278 independent and 341,377 dependent layouts reproduced the empty frontier. This excludes this prefix family under its stated budget.

The separate direct 63-gate synthesis query fixed the same ordinary prefix through OR(1,3), with **at least** 19 guard reads. It encoded 52 positives plus four selected negative tests. CaDiCaL had 90 seconds. The result was **UNKNOWN**, with zero decoded candidates. All 468 distinct negative tests enter the separate certificate and conflict-graph replays.

## What a third receiver buys

Start the negative-row graph with the 17-gate signature and the separation by operands 3 and 15. Fix two subsequent AND receivers on the OR pairs (12,22)/(10,22) and (4,11)/(8,11). Replaying the earlier certificate on these same negative-row splits gives a 39-color parent graph. A further pair of operand columns removes an edge only when both operands differ across it. Remaining color labels are arbitrary functions on the tested rows.

| Third receiver | Minimum residual colors | Witness |
|---|---:|---|
| Two arbitrary Boolean functions on the rows | 20 | Use the low bit of a 39-color label for both operands. Conversely, one operand bit and a proper residual label color the parent graph. |
| Two OR operands formed from the available wires and their guard masks | 21 | OR(10,12) repeated. Every possible first column carries a checked 21-clique in one fiber. |
| Physical OR operands whose product escapes domination by either operand or its guard mask | 25 | OR(4,5) and OR(10,12), with a 25-clique and a 25-color partition. |

There were 3,594 first columns, giving 2,723 distinct negative-row splits up to complement. The enumeration checked 6,460,215 unordered independent layouts and 518,051 dependent layouts. The counts refer to separate enumerations. The second OR in a dependent layout may use the first OR or its guard mask. With 292 checked 25-cliques, only two first columns escape the fiber test, and neither can complete a dominance-escaping pair below 25. A separate catalog of 324 checked 26-cliques leaves ten projections up to exchanging and complementing operands. Seven have exact chromatic number 25 and three have exact chromatic number 26. **Exactly 13 independent and zero dependent dominance-escaping layouts attain 25**; all others need at least 26.

For each of the three harder projections, the lower witness consists of 51, 52, or 51 vertices (in projection order) with independent-set size at most two. Thus all require at least 26 colors. Thirty-second CaDiCaL queries found three 26-colorings, validated on all 468 vertices. Discovery used greedy cliques and colorings, one-second bounded clique searches on difficult fibers, and six-second 25-color queries. The three initial timeouts were recorded as UNKNOWN. Fifteen-second alternative-pinning attempts and 30-second tabu-coloring attempts did not yield 25-colorings on these projections. Separate integer packing witnesses settled the lower bounds. Two were obtained from six-second HiGHS objectives on induced subsets and one from a five-second restricted LP with integer maximum-weight independent-set pricing. Replay enumerates the maximal independent sets on each small witness support and checks the explicit coloring directly. No timeout or floating-point objective is accepted as a lower bound.

## Lean checks and file comparisons

Two self-contained files certify concrete layouts on all 624 negative orbit addresses (468 distinct rows) and all 52 positive flags. Each supplies a clique whose edges have positive witnesses, and a proper coloring of matching size. Lean 4.36.0 and the upstream checker at `d667e87931366d16a0380297f19024953d7b1db3` returned **ACCEPTED (check)** for both recorded research statements. The kernel rechecked 2,028 constants for each, with propext, Quot.sound and Classical.choice. The 87 pinned definitions and each file's SHA-256 were checked against the manifest. Both passed the plain-source guard.

| Last two ORs | Exact colors | Source SHA-256 | One-file fork comparison |
|---|---:|---|---|
| (4,5) and (10,12) | 25 | `970e0321f0967448d2041b2351e255e8b42373de90fcc1ef13fc6c744d7b6f84` | [25-color lemma](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-third-receiver-twenty-five) |
| (10,12) and (4,23) | 26 | `8ad41922efd9e8f45a0fdb5e08ca11bb32c3c4ce22230d1eb27cac6574be92a6` | [26-color lemma](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-third-receiver-twenty-six) |

The exhaustive physical minimum is a finite, independently replayable computation. The Lean statements concern the two individual layouts. Neither the color minimum nor the conditional circuit exclusion establishes the unrestricted 63-gate lower bound.

## Next checkpoint and reproduction

Cumulative circuit-floor coverage is 56/78 raw pairs and 1,264/2,585 third columns. The cumulative archive contains 5,053 ranks with decompressed SHA-256 `196261c7290cba0f76df0fac93a7e3573a4b640411920d58e82a1ec377ec0daf`. Next is **OR(1,10)**: 766 independent products, 164 dependent, 866 distinct, 334 maximal; decompressed frontier SHA-256 `4fdaba1b10b5d61ece2595731a0ff1745344544e3163a8e1924c710fe0eac8d1`.

Run from the research checkout with the pinned toolchain and mathlib cache:

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_third_receiver_optimum.py
python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-57.json.gz 414e7482aeabcc0c1a3b62e1faa82b21b2426d726753285c416d92e80056c677 58 --pair 1 3 --fresh --write-to /tmp
for n in PlaneThirdReceiverTwentyFive PlaneThirdReceiverTwentySix; do
  node tools/check-lean.mjs "lean/PEqualNP/Research/$n.lean" "research/statements/$n.txt" check
done
```
