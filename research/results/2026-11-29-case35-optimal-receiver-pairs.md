# L-meta-2625 · case 35 · the exact 67-color threshold

Start from `f950aa27148d0ac560858c07e1ffd7b412ee846a`. The project snapshot generated at 16:27:50 UTC on 28 November marked the unrestricted question as a conjecture. The targeted standard desk returned no lease ("not open"). There was no lease to renew or release. The fork had 82 prepared branch heads. All four upstream PRs by seankim96 were closed. PRs [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were accepted and merged with no outstanding review requests. A second project snapshot generated at 16:45:46 UTC still reported conjecture.

## A sharp receiver-capacity lemma

After the 17 fixed physical gates of case 35 and ordinary AND(3,15), label the negative orbit parameters by colors. Two negatives conflict if one of the 52 flags witnesses the base conflict and the existing receiver does not distinguish it. A new receiver may distinguish a conflict when **both** its operand bits differ between the two endpoints. The 624 orbit parameters decode to 468 distinct negative tests.

For any number $t$ of freely chosen Boolean operand pairs and any number $k$ of residual labels, all conflicts can be separated exactly when $k 2^t ≥ 133$. A proper coloring with 133 colors and a clique with 133 vertices certify the starting value. Given separating operands, append the first bit of each pair to the residual label to get a proper coloring. Conversely, a color can be encoded as a residual label and a bit vector, and each bit can be used as both operands of its pair. In particular, no one-receiver layout can use 66 residual colors.

Two distinct physically available ORs, `OR(12,22)` and `OR(10,22)`, attain 67. The file certifies a 67-class partition for these exact operands. Its certificate checks conflicts inside every class and maps every orbit address back to its decoded assignment. The gates that would compute arbitrary residual labels are not priced by this statement.

The project checker returned **ACCEPTED (check)** for this recorded research statement on pinned Lean 4.36.0, against upstream commit `a8f1a0372ce30aab24a8b807f4c5a8ea5c0f156e`. The kernel rechecked 2,238 constants with axioms propext, Quot.sound and Classical.choice. The manifest's 87 definition hashes and the theorem source hash `53cc94771366ef5f425f857b1be1f1e7cf145173caac0b5e5f87ae7a8b2a03db` matched the checked files. The plain-source guard passed. The [one-file proof comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-free-receiver-capacity) is available on the fork. No upstream PR was opened without a desk lease.

## All 78 raw point-pair third ORs

Fix ordinary gates one and two as AND(3,15), OR(12,42). The third ordinary gate is OR(i,j) for an unordered pair of distinct raw points among 0 through 12. Consider legal fourth and fifth OR columns with the previously defined guard masks. The following counts certify the threshold for an **arbitrary residual coloring**. They count each physical truth column on the 520 tests once per relevant enumeration.

| Enumeration | Layouts | Exactly 67 colors | At least 68 colors | Exactly 67, product escapes operand and guard-mask dominance |
|---|---:|---:|---:|---:|
| Independent fourth/fifth ORs, unordered with repetition | 286,942,142 | 1,246 | 286,940,896 | 648 |
| Dependent fifth ORs, distinct outputs per fourth | 26,703,354 | 3,902 | 26,699,452 | 0 |

The two enumerations can overlap. Across all 78 third ORs there are 211,524 occurrences of fourth columns. Exactly 398 of them admit 67 colors with a free partner. In 77 cases there are five such columns, every one of their 15 independent pairs attains 67, and 49 dependent layouts attain 67. The exception is the third OR(5,12), with 13 eligible columns, 91 independent pairs and 129 dependent layouts. All eligible fourth columns can be paired with each other within the same case.

The threshold replay begins with 36 checked base cliques of size 133. If a clique retains 68 vertices in one operand fiber, no possible partner can separate the edges among those vertices. Complements induce the same split, as do physically different columns with the same negative bits. The certificate catalog handles the 31 remaining splits needed across the potential fourth/fifth pairs with explicit cliques or partitions of both fibers. Seven unordered split pairs remain after applying the single-operand tests. Each has an explicit proper 67-color partition of its residual graph. Every positive result is attained, and every exclusion has a clique lower bound. Full coloring numbers above 67 were not determined by this census.

For the specific third OR(1,4) and fourth OR(12,22), 13 out of 2,854 fifth ORs attain 67 (5 independent plus 8 additional dependent). Three of these 13 give products that escape operand and guard-mask dominance. A separate matching/Hall ledger shows that 11 of the 13 can use the original prescribed fiber partitions. Two more attain 67 by allowing different partitions.

Witness discovery used greedy coloring, deterministic clique searches (up to 150 randomized tie-breaking sweeps per fiber) and 45-second CaDiCaL coloring budgets as needed. One fiber query timed out and another reported UNSAT without a saved proof. Neither verdict is used as an exclusion. An independently checked 72-clique from a 15-second single-thread HiGHS LP and a reused checked clique settle the two cases. Replaying the catalog and the per-third-OR CSV needs no optimizer or SAT solver.

## Restricted circuit search

The circuit search fixes total size 63, the case-35 physical prefix, exactly 19 ANDs reading guard wire 32, and a suffix of ten ordinary ANDs and nineteen ORs. Ordinary gates one and two are the same as in the color census. Gates four and five are ORs. The sixth ordinary gate is an AND with operands from the independent or dependent layouts under test. All integer floor certificates are replayed against the 52 positives and 468 negatives. The OR floor must exceed the remaining budget of 19 to exclude a layout.

For third OR(1,4), the starting frontier contained 754 independent and 210 dependent products, with 913 distinct products and 455 maximal representatives. Grouped floor certificates (141 at 20 ORs, 76 at 21 ORs) left ten products. Seven weighted floor-20 certificates then left none. A fresh enumeration checked 3,684,255 independent and 342,765 dependent layouts. The intermediate continuation was OR(1,11), digest `f55410eed6ca4e574801fb478176bdbc8ca757e6638347a072d0c5c18820ec58`.

For third OR(1,11), there were 781 independent and 222 dependent products, with 956 distinct products and 374 maximal representatives. All 209 grouped certificates replayed (129 at floor 20 and 80 at floor 21). No weighted witnesses were needed. There were zero products left in either enumeration. The direct SAT query for this branch also returned UNKNOWN.

Four workers tried groups of four maximal representatives and halved unsuccessful groups. Positive packings were checked exactly. Weighted witness discovery used one-thread HiGHS MILP, at most 12 seconds per objective. Only the reconstructed integer certificates counted. A direct CaDiCaL synthesis query for each tested third OR used at least 19 guard reads, all positives and two negative seeds in the initial encoding, 56 encoded rows, and a 90-second wall-clock budget per query. Both direct verdicts were UNKNOWN, zero decoded candidates.

## Continuation

The fresh product enumeration for OR(1,11) covered 3,684,255 independent and 342,761 dependent layouts. With both new branches closed, circuit-floor coverage is **54/78 raw pairs** and **1,262/2,585 third columns**. The verified archive contains 4,681 ranks; its decompressed SHA-256 is `9892359031e6dbfb0961a4fb5585458c911ad947648093c40eb4d42668c54f26`.

Continue the restricted circuit search at **OR(1,8)** with 819 independent products, 176 dependent products, 935 distinct products and 352 maximal representatives. The frontier is `case35-h19-1-8-sixth-frontier-56.json.gz`, decompressed SHA-256 `3a8632c1b5935d5e6ef7749148b0e2775c4dfb297961402f46052afb815e68ff`. The 78-case coloring census already includes this third OR; its circuit-floor search is still open.

## Reproduction

From the research fork root:

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_67_colors.py
python research/order3_case35_palette_deficiency.py verify --third 1 4 --pin 12 22 --session 56
python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-55.json.gz 59150c14c62962f39f0dcc5d0839e1fdf6621f4ddf3395063aeb089facb8c98c 56 --pair 1 4 --pair 1 11 --fresh --write-to /tmp
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneFreeReceiverCapacity.lean research/statements/PlaneFreeReceiverCapacity.txt check
```

The Lean statement concerns the receiver-color relaxation. The numerical census classifies finite layouts, and the OR floor certificates exclude conditional circuit subfamilies. The unrestricted 63-gate question is still open in the latest checked project snapshot.
