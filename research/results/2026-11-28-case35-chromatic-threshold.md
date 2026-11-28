# L-meta-2625 · case 35 · two further raw pairs and the 133-color threshold

Start from research commit `d0546b7157f2f02f8253087c41cad9e3f8a06431`. The desk snapshot generated at 14:22 UTC on 28 November still marked the unrestricted 63-gate question as a conjecture. The targeted standard desk request returned no lease for L-meta-2625. There was no heartbeat or release due. At the start, the fork had 77 branch heads and all four upstream PRs by seankim96 were closed. PRs [#7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [#8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were checker-accepted and merged, with no requested review changes.

## Two closed cases at the 19-OR budget

Fix case 35's 17 physical gates, total size 63, exactly 19 physical ANDs reading guard wire 32, ten ordinary ANDs and nineteen ORs in the suffix. Ordinary gates one and two are AND(3,15), OR(12,42). Ordinary gate three is the specified raw OR, four and five are variable ORs with the prior mask and dependency rules, and six is AND. All ranks use 52 positive tests and 468 distinct negative tests.

| Third ordinary gate | Initial products (maximal) | Replayed floor 20 / floor 21 | Independent / dependent layouts freshly enumerated | Remaining |
|---|---:|---:|---:|---:|
| OR(7,9) | 989 (369) | 78 / 67 | 3,676,116 / 342,118 | 0 |
| OR(0,9) | 875 (317) | 50 / 81 | 3,657,160 / 340,783 | 0 |

Grouping began with four representatives per batch, with failed batches split in half. Four workers searched greedy negative cliques and exact positive packings, with no per-packing time cap. Both weighted queues were empty. All 276 integer records replayed independently and all exceed the 19-OR budget. Two separate direct CaDiCaL queries per the previous synthesis encoding (one for each third OR, with at least 19 guard reads, 90 seconds per query) both returned **UNKNOWN**, 56 rows, zero decoded candidates.

The cumulative rank archive has 3,859 records and SHA-256 `d473be1febd9443b9da9f7024c2405e3f3352f61579c40cf29092c1ff7ecf718` over decompressed canonical data. Coverage is 50/78 raw pairs and 1,258/2,585 third columns. Continue with **OR(4,9)**, 716 independent and 173 dependent products, union 828, including 325 maximal representatives. Its frontier digest is `f0c654039e6a6c239d2526d8e1b080727a375fa0ca0be3657a6c9df2a1056aab`.

## Exhaustive chromatic threshold for two OR operands after OR(7,9)

Start with the conflict graph on the 468 negative rows, reconstructed independently from all 52 positive flags through the 17 fixed gates, removing the conflicts already separated by AND(3,15). The two ORs under test feed the next AND receiver. Its operands remove an edge exactly when both operands differ on its endpoints. Colors denote unrestricted residual labels without a gate-synthesis cost.

The upper bound for every such residual graph is the same 133-coloring of the starting graph. Across 2,711 fourth OR truth columns and 58,672 distinct physical columns available in either position, the following threshold classification is exhaustive. Independent pairs count unordered pairs with repetition. The dependent enumeration counts each distinct fifth truth column obtainable using the fourth output or its guard mask, once per fourth column. These two enumerations can contain the same truth-column pair.

| Enumeration | At most 132 colors | Exactly 133 colors | Total |
|---|---:|---:|---:|
| Independent | 3,404,745 | 271,371 | 3,676,116 |
| Fifth OR allowed to use fourth output, counted as above | 325,521 | 16,597 | 342,118 |

A list of 36 explicit base cliques of size 133 suffices: a layout needs 133 colors exactly when at least one operand is constant on at least one listed clique. In particular, 102 of the 2,711 independent columns force 133 colors whatever the partner. The upper bounds on the other layouts follow from the checked palette. Two classes may merge if each cross edge has both operands differing. If a whole-class merge fails, all vertices of one class may instead move to individually compatible classes. Their mutual independence makes the choices consistent. After whole-class merges and the clique tests, 16,816 independent and 133 dependent layouts needed this last step. A merged or redistributed coloring gives an upper bound of 132; smaller optimal color counts are possible.

For fourth OR(15,41) a shared 132-clique also supplies a lower bound. Among its 2,819 distinct fifth OR columns, **2,700 have chromatic number 132 and 119 have chromatic number 133**. These split as 2,609 / 102 among 2,711 independent choices and 91 / 17 among 108 additional dependent choices. Both values require eight unrestricted Boolean bits.

To discover witnesses, we started with checked greedy cliques and colorings, then refined 314 distinct negative-row projections for the fixed pin. HiGHS ran single-threaded with 15 seconds per LP objective. LP supplied exact integer witnesses on 47 projections, and 267 CaDiCaL queries returned SAT with an 8-second budget per query. The last five projections of the broader sweep each yielded a 133-clique from the 15-second LP search. The final threshold replay needs only combinatorial checks, using the stored original-graph coloring and cliques.

## Exact cost if each fiber's coloring is prescribed

For every physical fifth OR, the separate palette ledger records an injective partial matching and a Hall-deficient subset attaining the same number of missing partners. New colors can be assigned one per unmatched class. This verifies the minimum for those fixed within-fiber color classes.

- With OR(10,11) as fourth gate, 13 of 2,854 fifth columns admit the prescribed coloring with 69 colors (four independent and nine additional). The other columns need between 70 and 133 colors with these classes.
- With OR(15,41) as fourth gate, 1,261 of 2,819 fit the prescribed 132-color palette, and the fixed-partition optimum runs up to 137. Allowing other partitions raises the number attaining 132 to 2,700. The additional 1,439 mates illustrate why a failed matching on one palette cannot rule out a better coloring.

## Reproduction on the research fork

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python research/order3_case35_h19_extend_census.py research/results/case35-h19-verified-ranks-53.json.gz b9e1918fc3af95298cab3c1f2a18f8d828f2c9b8a638e1187714c6f5d5db39c7 54 --pair 7 9 --pair 0 9 --fresh --write-to /tmp
python research/order3_case35_palette_deficiency.py verify
python research/order3_case35_receiver_threshold_sweep.py verify
```

The restricted circuit exclusions and chromatic census were independently replayed as finite computations. The Lean statements below establish general combinatorial reductions used to interpret those computations. Neither route proves the unrestricted 63-gate lower bound.

## Kernel-checked reductions

The reference checker and definition environment are upstream commit `ba82048f8f4e97df6e517bfac299fd1c67c3b060`, with pinned Lean 4.36.0. Each research module is paired with its standalone statement in `research/statements`. The checker invocation is `node tools/check-lean.mjs lean/PEqualNP/Research/NAME.lean PATH/TO/NAME.txt check` from the upstream checkout containing that one source.

- [PlaneReceiverCliqueFiber](https://github.com/open-goat/pequalnp-proofs/compare/ba82048f8f4e97df6e517bfac299fd1c67c3b060...seankim96:pequalnp-proofs:research/l-meta-2625-receiver-clique-fiber) proves that a set is a residual clique exactly when it is a base clique and one operand is constant on the set. It permits arbitrary operand types.
- [PlaneReceiverPaletteDeficiency](https://github.com/open-goat/pequalnp-proofs/compare/ba82048f8f4e97df6e517bfac299fd1c67c3b060...seankim96:pequalnp-proofs:research/l-meta-2625-receiver-palette-deficiency) proves that at most d extra colors suffice for two prescribed fiber partitions exactly when every subset S of left classes has at least |S| − d compatible right classes. Compatibility is defined by the cross edges that still need separation.
- [PlaneIndependentColorExtension](https://github.com/open-goat/pequalnp-proofs/compare/ba82048f8f4e97df6e517bfac299fd1c67c3b060...seankim96:pequalnp-proofs:research/l-meta-2625-independent-color-extension) characterizes when an independent uncolored set can be reassigned while retaining every existing label. Each uncolored row needs one label absent from all its colored neighbors. This justifies the remaining upper-bound step after whole-class merges.

The last public project snapshot consulted in this session, generated at 14:38 UTC, still classified L-meta-2625 as a conjecture. The one-file proof branches are research contributions on the fork. No upstream PR was opened without a desk lease.

All three standalone statements returned **ACCEPTED (check)**, each with 1,715 project constants rechecked and only propext, Classical.choice and Quot.sound. The 87 definition-source digests and the sole research-module digest in each manifest matched source. All three files passed the repository's plain-source check.
