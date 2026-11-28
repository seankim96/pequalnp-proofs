# L-meta-2625 · case 35 · one pinned receiver operand

Parent research head `f9ee3f4a659f94d5ee86c1696ff0d479aaa9d15f`. The 2026-11-28 14:00 UTC public snapshot classed the unrestricted 63-gate question as a conjecture. The targeted desk returned no lease. The fork had 75 prepared branch heads at the start. All four existing account PRs were closed; #7762 and #8170 had been accepted and merged, with no review requests or inline change requests.

## OR(9,11) excluded in the specified sixth-AND branch

Use all 52 positive and 468 distinct negative tests, case 35's fixed 17 physical gates, total size 63, exactly 19 physical guard reads of wire 32, and a suffix budget of ten ordinary ANDs and nineteen ORs. Its first three ordinary gates are AND(3,15), OR(12,42), OR(9,11). Ordinary gates four and five are ORs with allowed masks and dependencies, and the sixth is AND.

The initial independent and dependent sets had 812 and 246 products, union 1,009 with 462 signed-maximal representatives. The grouped pass supplied 217 exact OR-floor certificates (147 at 20, 70 at 21), leaving four dependent products with two maximal representatives. The weighted pass produced two further floor-20 certificates. Full integer replay excluded both residual sets. A fresh enumeration of 3,681,541 independent and 342,626 dependent OR operand pairs agreed byte-for-byte. Independent direct CaDiCaL synthesis with at least 19 guard reads, 90 seconds, 56 encoded rows, zero decoded candidates: **UNKNOWN**.

Grouping used four workers, batches of four split on failure, greedy negative cliques and exact positive packing; no per-packing time cap. For hard representatives HiGHS had one thread and 12 seconds per objective. Only explicit witnesses passing integer replay entered the rank archive. The intermediate census was 47/78 raw pairs and 1,255/2,585 third columns. The OR(9,10) continuation contained 783 independent and 236 dependent products, union 966 with 425 maximal representatives.

## Optimal free receiver bits with one specified operand

Start with the graph on 468 negative tests, checked from the 52 positive flags through the 17-gate physical prefix. Delete edges already separated under both operand choices at AND(3,15). Pin one side of another AND receiver to one of the 2,713 distinct fourth-OR truth columns available after OR(9,11). The opposite operand may be any Boolean column. The number of unrestricted colors still needed equals the larger chromatic number of the two induced subgraphs where the pin is false or true. Every mate leaves all within-fiber edges, and choosing the pin itself as mate removes every cross-fiber edge. This calculation allows arbitrary Boolean receiver bits and ignores their gate synthesis cost.

There are 1,967 unordered negative-row splits. Greedy cliques and explicit proper colorings resolved 2,711 of the 2,713 bit widths immediately. Two additional clique witnesses were found by maximizing fractional independent-set packing with a 15-second HiGHS LP budget per fiber; their entries were independently checked against the graph. The replay checks every clique edge, every color class and all negative rows on both fibers. **2,533 pinned columns require exactly seven further bits and 180 require exactly eight.** For the two exceptional pins the fiber chromatic numbers (false, true) are (64,69) for OR(10,11) and (42,132) for OR(15,41).

For each exceptional pin, retain the two fiber partitions, pad the smaller palette with empty classes, and match classes across the fibers. Two classes may share a color if every old edge between them is separated by the other operand. Of 2,713 possible independent OR mates, 4 admit a perfect matching at 69 colors for OR(10,11); 3 give a product undominated by either operand or its mask. These three mates are OR(11,22), OR(10,22), OR(5,10). For OR(15,41), 1,198 admit a 132-color matching; 948 also escape the operand-dominance test. Each matching was checked on original cross edges; each failed matching has a checked strict Hall deficiency. These counts fix the individual fiber partitions; rejection leaves other partitions possible. An OR mate may still fail unrelated circuit constraints.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_pinned_operand_census.py verify
python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-52.json.gz 9da4d6f7d67b299a6c62ddb7ee190593d7f6de9fe3057d65ea69cfc32e02182d 53 --pair 9 11 --fresh --write-to /tmp
```

## Allowed mates on a prescribed coloring

`PlaneConstrainedReceiverMate` eliminates an unknown Boolean partner subject to per-row admissibility conditions. Take the graph of edges whose endpoints share a color. The pinned operand must separate every such edge. Within each connected component the mate must equal the pin everywhere or complement it everywhere. A mate exists precisely when the component contains no two rows forcing opposite choices, including an empty row-domain as a self-conflict. The equivalence holds for arbitrary vertex and color types.

Pinned Lean 4.36.0 on upstream `9241825cef54004809368b01802d295674f7d864`. Project checker `check` against `research/statements/PlaneConstrainedReceiverMate.txt`: ACCEPTED, 1,717 project constants rechecked. All 87 definition hashes and the proof-module hash matched source. This is a structural reduction for the receiver relaxation.

## Kernel-certified threshold 69 with a physical upper witness

`PlaneTenElevenReceiverThreshold` proves that, after pinning the operand OR(10,11), **every Boolean partner** leaves a residual graph requiring at least 69 colors. The particular physical mate OR(11,22) attains 69. The proof decodes all 624 orbit parameters, reconstructs each of the 52 positive flags and all 17 fixed gates, and includes the earlier AND(3,15) receiver. For the lower bound it verifies a 69-clique in the true fiber, with an explicit positive flag for all 2,346 distinct pairs. For the upper bound it verifies the assignments to 69 color classes, including every test parameter. This gives an exact threshold with a specified pin and a synthesizable mate; the free color bits themselves still have no synthesis constraint.

The unmodified upstream checker at `9241825cef54004809368b01802d295674f7d864` returned ACCEPTED on the standalone statement in `research/statements/PlaneTenElevenReceiverThreshold.txt`, rechecking 2,028 project constants with only propext, Classical.choice and Quot.sound. All 87 definition hashes matched upstream. The source digest is `b45af8b6f95c675a77bcb65cc8a75b2406f70f70ba8c78a283df51922d546949`. Both one-file proof branches also passed the repository's plain-source check.

- [Exact 69-color theorem](https://github.com/open-goat/pequalnp-proofs/compare/9241825cef54004809368b01802d295674f7d864...seankim96:pequalnp-proofs:research/l-meta-2625-ten-eleven-receiver-threshold)
- [Constrained-partner reduction](https://github.com/open-goat/pequalnp-proofs/compare/9241825cef54004809368b01802d295674f7d864...seankim96:pequalnp-proofs:research/l-meta-2625-constrained-receiver-mate)

## All fifth ORs classified at 69 colors, allowing new fiber partitions

Fix fourth OR(10,11). Enumerate all fifth OR columns, allowing the fifth gate to use the fourth output directly or masked by guard 32. There are 2,850 distinct 520-row columns: 2,713 independent candidates and 137 additional columns from dependencies. **Exactly 23 mates attain 69 colors**, 14 independent and 9 additional. Each is certified by explicit colors on all 468 original negative rows. The other **2,827** have a checked clique of at least 70. These verdicts allow every coloring.

For the 2,713 independent choices the single-operand fiber lower bounds eliminate 2,691 immediately. Of the remaining 22, four were certified by palette matching. On the other 18 we checked new cliques or colorings on the full residual graph. One 69-color palette was found by direct CaDiCaL on candidate 1783 (independent-column numbering), with a 120-second limit; its actual verdict was SAT and its decoded coloring passed independent replay. The 137 dependent additions gave 128 above-threshold cliques and 9 colorings. A 15-second LP budget per objective and greedy searches were used only to find witnesses; the final census verifies the integer witnesses and needs no solver.

Thirteen of the 23 optimum mates produce a product not dominated by either operand or its mask. Exactly five also escape all the earlier individual wires and their guard masks: OR(12,22), OR(22,44), OR(11,22), OR(8,21), OR(11,14). All five have unmasked operands. This filter concerns availability of a dominating *single* source, not the full subsequent circuit.

```sh
OPENBLAS_NUM_THREADS=1 python research/order3_case35_ten_eleven_mates.py verify
```

## Minimum free bit width of every physical fifth OR with the fourth pin fixed

At fourth OR(10,11), 2,668 of the 2,850 fifth OR truth columns require exactly seven unrestricted additional bits, and 182 require exactly eight. A checked clique gives the lower bound and a full proper coloring gives the upper bound. The fixed pin already forces 69 colors for every mate. Six projections needed refinement beyond the initial bounds. Searches included 15-second HiGHS objectives and three CaDiCaL coloring models with a 30-second budget per query. The saved color partitions and cliques replay without a solver.

```sh
OPENBLAS_NUM_THREADS=1 python research/order3_case35_ten_eleven_mates.py verify --free-bits
```

## OR(9,10) excluded under the same sixth-AND constraints

Changing the third ordinary gate to OR(9,10) gave 966 distinct products. After 192 grouped records (139 with floor 20 and 53 with floor 21), 25 independent and two dependent products remained, with three signed-maximal representatives. Three further weighted floor-20 records closed the branch. The budgets and integer checks matched the OR(9,11) run above. Direct CaDiCaL synthesis separately returned UNKNOWN at 90 seconds, with 56 rows and zero decoded candidates.

Fresh enumeration of each branch considered 3,681,541 independent layouts and 342,626 dependent layouts. Both residual sets were empty. Together the 414 new records raised the cumulative rank count to 3,583, with digest b9e1918fc3af95298cab3c1f2a18f8d828f2c9b8a638e1187714c6f5d5db39c7. The restricted census now covers 48 of 78 raw pairs and 1,256 of 2,585 third-gate columns. The next raw pair is OR(7,9): 851 independent and 227 dependent residual products, union 989, with 369 maximal representatives. Successor digest fdf95dc8af6d526609a9f59404f51f506e9fa6518c899519a27d081053512225.

```sh
OPENBLAS_NUM_THREADS=1 python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-52.json.gz 9da4d6f7d67b299a6c62ddb7ee190593d7f6de9fe3057d65ea69cfc32e02182d 53 --pair 9 11 --pair 9 10 --fresh --write-to /tmp
```

The public project snapshot at 14:16 UTC still classified the unrestricted problem as conjecture. This session held no standard assignment lease and submitted no upstream PR.
