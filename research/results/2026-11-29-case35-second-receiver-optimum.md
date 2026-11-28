# L-meta-2625 · Case 35 after OR(1,8)

Parent research checkpoint `9b915520fd3a3d225a2aa7312389776269814a3c`. The public snapshot generated at 17:24:35 UTC on November 28 (02:24:35 on November 29 in Korea) listed the unrestricted 63-gate question as a conjecture. The standard desk returned no lease for L-meta-2625 ("not open"). No heartbeat or release was due. A second project snapshot at 17:30:48 UTC still listed the unit as a conjecture. All four PRs by seankim96 were closed. PRs [7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were checker-accepted and merged, with no pending review requests. The fork listed 83 branches before this contribution.

## How much does a second physical receiver buy?

Take the previous run's 17-gate signature, ordinary AND(3,15), OR(12,42), and third ordinary OR(1,8). Feed the two ORs (12,22) and (10,22) to the next AND. The remaining conflict graph on the 468 negative rows has chromatic number 67 by the preceding checkpoint. A further receiver on Boolean columns u,v removes a conflict precisely when both u and v differ between its endpoints. The remaining color labels are free and need not be circuit-realizable within the gate budget.

For the new pair, allow each operand to use an OR of two available wires, with either OR input optionally intersected with guard wire 32. The second operand can also use the first OR's output or its guard mask. With 3,137 possible first columns (2,331 unordered negative-row splits), the enumeration has 4,921,953 unordered independent pairs and 423,956 dependent layouts. These two counts may overlap.

| Restriction on the second receiver | Least residual colors | Attaining operands |
|---|---:|---|
| Free operands on the rows | 34 | Split a 67-color label into a residual label and a bit, used for both operands |
| Physical OR choices | 38 | OR(11,14) used twice, or OR(8,18) used twice |
| Physical choices whose AND escapes dominance by either operand or its guard mask | 39 | OR(4,11) and OR(8,11) |
| Both operands fixed to the two distinct 38-color first choices | 40 | OR(11,14) and OR(8,18) |

The free-pair lower bound follows by appending one operand bit to the residual label. For the physical lower bound, 415 checked cliques of size 39 rule out all but two first columns at threshold 38. Each exceptional column admits a 38-coloring when repeated and preserves a 38-clique inside one operand fiber for every mate. For the dominance-filtered search, every surviving projection at threshold 38 is the crossed pair in the last table row, up to swapping operands and complementing negative-row bits. Its actual chromatic number is 40. A separate checked coloring and lower witness give the attaining 39-color example.

A second threshold replay classifies every dominance-escaping layout at 39 colors. A catalog of 503 checked 40-cliques screens operand fibers. There are 21 residual projections requiring a separate witness. Exactly 18 independent layouts attain 39 and zero dependent layouts do. All other dominance-escaping layouts need at least 40 colors. Fourteen 30-second coloring queries returned SAT and supplied independently checked partitions. These counts concern the two distinct enumerations above.

## A 40-color lower bound beyond the largest clique

For the crossed pair, a 38-clique survives. Any surviving clique is contained in a single fiber of at least one operand: pairwise equality of the first or second coordinate forces one coordinate to be constant throughout a clique. Each such fiber has a checked 38-coloring from the repeated-operand layout, so the largest clique has size exactly 38.

The stronger lower bound uses 80 negative rows. Every triple contains a conflicting pair, so each color occurs on at most two of the 80 rows. The resulting 40-color lower bound is attained by a partition of all negative rows. The Lean file validates positive witnesses for the conflict edges, checks the triple condition, proves the counting bound by injecting the selected rows into colors paired with a Boolean, and verifies the coloring on all 624 orbit addresses and 52 positive flags. The project statement for the new research lemma concerns this fixed graph.

The official checker judged the recorded research statement **ACCEPTED (check)** using Lean 4.36.0 at upstream commit `ce2dc942459dbe9a43c3597ffbc47647b81c24c0`. The kernel rechecked 2,030 constants, using propext, Quot.sound and Classical.choice. All 87 pinned definition hashes and the theorem source hash `9795c01c7b0c70683c88172aa02e9be2606a4ce39d9615fff61fa31ee6c7dc49` were verified. The plain-source guard passed. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-second-receiver-forty) is available on the fork. The desk did not issue a lease for an upstream PR.

The packing was discovered with a single-thread HiGHS LP (15 seconds per objective). Its final witness has 80 unit weights and capacity two. A CaDiCaL coloring query with a 45-second budget returned SAT at 40 colors. The replay validates the integer packing and full coloring independently. The separate physical search used greedy cliques/colorings, 15-second LP objectives and up to 30 seconds per 39-color SAT query. Only checked witnesses contribute a numerical bound.

## Circuit exclusion and solver budgets

The independent circuit search fixed size 63, exactly 19 ANDs reading guard wire 32, a suffix of ten ordinary ANDs and nineteen ORs, and ordinary gates AND(3,15), OR(12,42), OR(1,8), followed by two ORs and an AND under the recorded dependency rules. Its input frontier had 819 independent and 176 dependent products, 935 distinct products and 352 maximal representatives. Four workers tried batches of four representatives, splitting failed batches. All 209 grouped certificates replayed (127 at floor 20, 82 at floor 21). Eight products remained. Six weighted certificates, discovered by single-thread HiGHS with 12 seconds per objective, all replayed at floor 20 and excluded the rest. These floors exceed the available 19 ORs. The direct CaDiCaL synthesis query used at least 19 guard reads and a 90-second time budget. It returned **UNKNOWN**, 56 encoded rows, zero decoded candidates.

A fresh enumeration covered 3,684,255 independent and 342,765 dependent layouts of this circuit branch. Cumulative circuit-floor coverage is **55/78 raw pairs** and **1,263/2,585 third columns**. The archive has 4,896 ranks, with decompressed SHA-256 `414e7482aeabcc0c1a3b62e1faa82b21b2426d726753285c416d92e80056c677`. Continue with **OR(1,3)**: 702 independent and 238 dependent products, union 895, with 333 maximal representatives. The new frontier digest is `c2af99ac165c48e8cf5d63d1be1799c835c3623e5d0f89d9e31b6734e6020083`.

## Reproduction

From the research branch, with the repository's pinned toolchain and mathlib cache:

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_second_receiver_optimum.py
python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-56.json.gz 9892359031e6dbfb0961a4fb5585458c911ad947648093c40eb4d42668c54f26 57 --pair 1 8 --fresh --write-to /tmp
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSecondReceiverForty.lean research/statements/PlaneSecondReceiverForty.txt check
```

These are conditional circuit exclusions, a numerical classification of physical receiver choices, and a formal chromatic-number lemma. The unrestricted 63-gate question remains open.
