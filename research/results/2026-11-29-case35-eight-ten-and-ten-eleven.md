# Case 35: raw OR(8,10) and OR(10,11)

L-meta-2625, checkpoint 69, 2026-11-29. Parent commit `100b2be1fe4eccfad37be274676041125bb94581`. At 14:30 KST the public map recorded the assignment as a conjecture. The standard desk returned no lease (not open). No lease was held, renewed or released. Both #7762 and #8170 were merged, with no formal reviews pending. Four authored upstream PRs and 97 fork heads were inspected.

## Exact integer exclusions

Continue the checkpoint-67 case-35 prefix through OR(39,40), AND(7,41), AND(3,15), OR(12,42). Fix the next OR to one named raw point pair. The high-guard branch has exactly 19 ANDs reading wire 32, ten ordinary ANDs in total, and at most 19 suffix ORs. Both surviving sixth-AND frontiers are independent products. An integer lower bound of 20 or 21 on suffix ORs excludes a candidate under these constraints.

The repository's native Python replay reproduced all eleven checkpoint-68 certificates and the exact 383 survivors from 463. Its ranks were added to the 8,020 authenticated checkpoint-67 ranks to form the checkpoint-68 archive (decompressed SHA-256 `34347acd893619d6f8076a85d0dfc1e8285eb57200e30461a6e47582a86d06af`). OR(8,10) discovery used exactly those 383 survivors. OR(10,11) independently started with 484 candidates from the archive incorporating checkpoint 68. Each search used four workers, initial group size four, bisection and a supplementary weighted search on any surviving maximal products, with a 12-second HiGHS limit per objective and one solver thread per worker. Only witnesses that passed integer replay were counted.

For OR(8,10) the 123 grouped witnesses left seven columns with two maximal representatives. Two weighted floor-20 witnesses excluded all seven. For OR(10,11) all 484 candidates were covered by the 176 grouped witnesses and the weighted frontier was empty. The two targeted branches therefore contribute 867 newly excluded pair/product occurrences directly, before cross-pair reuse.

Combined integer replay on the checkpoint-68 archive:

```text
(8, 10) grouped [(20, 82), (21, 41)]
(8, 10) weighted [(20, 2)]
(10, 11) grouped [(20, 115), (21, 61)]
(10, 11) weighted []
closed 73 of 78; columns / previous donors / covered (2585, 1210, 1281)
successor (8, 11) 490 0 490 270 6da87ba81b2dfd3320b5f562092acb3c71fe514765082c31c8e7d4ff7f9caefd
cumulative ranks 8332 b22f38aab003b62dc2c4eef73faa2595ae5ef2fc302335c1dcc6ea3337c3fd91
```

Fresh enumeration checked the two targeted pairs and the next pair. All other surviving frontiers were also freshly enumerated. Residual independent occurrences across raw pairs total 2,661; the checkpoint-68 published total was 3,651, counting only the 80 direct exclusions. The 63-gate synthesis query on the OR(8,10) prefix used pinned CaDiCaL, a 90-second wall limit, all 52 positives, negative seeds 1 and 2 and at least 19 guard reads. The direct result was UNKNOWN on 56 encoded rows with zero decoded candidates. These branch-specific exclusions do not settle the unrestricted size-63 question.

| Remaining raw pair | Independent products |
| --- | ---: |
| (8, 11) | 490 |
| (7, 10) | 491 |
| (7, 8) | 526 |
| (7, 11) | 537 |
| (3, 8) | 617 |

## Receiver-coloring SAT reduction

A full k-clique uses every color once. A residual vertex can choose any anchor label whose anchor is a nonneighbor. Give every residual vertex one positive disjunction over legal labels and every adjacent pair one binary negative clause per shared legal label. This is satisfiable iff the graph has a proper k-coloring extending some coloring of the clique. In one direction, the original coloring provides a legal true literal by surjectivity of the anchor permutation. In the other direction, select one true legal literal per vertex and assign each anchor its own label. Extra same-vertex true literals require no clauses. The Lean statement expresses the fixed clique by an injective color map on Fin k and permits arbitrary residual vertex types.

Pinned toolchain: Lean 4.36.0. Upstream checker at `ec789bc8678ec0fa6ba0cd0149fe257b4571bf34`. Plain-source guard passed. Defining sources matched the checker manifest.

```text
ACCEPTED (check): PEqualNP.Research.PlaneReceiverAnchoredClauses; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1715 constants
```

All three reduced DIMACS encodings from checkpoint 67 were regenerated. Independent enumeration of their exact clause sets from the quotient edges and anchor incidences matched respectively 2,479 variables / 44,062 clauses (layout 87), 2,679 / 54,347 (188), and 2,622 / 53,656 (201). The finite checks compare these particular encodings. Their 13-colorability remains unresolved.

[One-file fork commit](https://github.com/seankim96/pequalnp-proofs/commit/e9091d894cefdec994ede46825a666a27cfbccc5) · [Compare with upstream](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-anchored-clauses).

## Reproduction

```sh
r=research/results
out=$(mktemp -d)
python research/order3_case35_eight_ten_partial.py
python research/order3_case35_h19_extend_census.py "$r/case35-h19-verified-ranks-68.json.gz" 34347acd893619d6f8076a85d0dfc1e8285eb57200e30461a6e47582a86d06af 69 --pair 8 10 --pair 10 11 --fresh --write-to "$out"
python research/order3_case35_h19_dependency_census.py "$out/case35-h19-verified-ranks-69.json.gz" b22f38aab003b62dc2c4eef73faa2595ae5ef2fc302335c1dcc6ea3337c3fd91 --fresh --include-independent
python research/order3_case35_receiver_list_core.py "$r/case35-fifth-receiver-list-cores-67.json" --dimacs "$out"
```

In the indicated upstream checkout, copy the one-file contribution and recorded statement to their matching paths and run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverAnchoredClauses.lean research/statements/PlaneReceiverAnchoredClauses.txt check`.
