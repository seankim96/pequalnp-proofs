# Case 35: raw OR(8,11) and independent receiver selectors

L-meta-2625, checkpoint 70, 2026-11-29. Continue fork commit `afa0d712f901c6605a3bb13652e605c7e0086130`. The exported map generated at 06:27:41 UTC marked this unit as a conjecture. The targeted standard desk returned no lease (not open). No lease was held. All four upstream PRs by seankim96 are merged. #7762 and #8170 have checker acceptance and no change requests. Reviewed 98 fork refs before starting.

## Circuit branch

Use the checkpoint-69 case-35 prefix through OR(39,40), AND(7,41), AND(3,15), OR(12,42); fix the following raw OR to (8,11). On the high-guard branch, exactly 19 ANDs read wire 32, ten ordinary ANDs occur in total and the suffix has at most 19 ORs. The starting frontier contains 490 independent sixth-AND products, with 270 maximal representatives, and zero dependent products. Its decompressed SHA-256 is `6da87ba81b2dfd3320b5f562092acb3c71fe514765082c31c8e7d4ff7f9caefd`. Only replayed integer floors greater than the 19-OR budget were admitted.

Search used four workers, batches of four maximal products and recursive bisection. Weighted search, if needed, used one HiGHS thread and 12 seconds per objective. Below are the two replays, the cumulative census, and an independent enumeration of every remaining raw pair.

```text
grouped
floor histogram [(20, 110), (21, 56)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
weighted
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
(8, 11) grouped [(20, 110), (21, 56)]
(8, 11) weighted []
closed 74 of 78; columns / previous donors / covered (2585, 1210, 1282)
successor (7, 10) 491 0 491 275 9dd97eb23cc9feb8367a749c952f0963691dac17f90680e95de49c9d48461052
fresh (8, 11, 2724, 3711450, 344830, 0, 0, 0, 0, '', 'covered', 'ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544')
fresh (7, 10, 2720, 3700560, 343917, 491, 0, 0, 491, '', 'open', '9dd97eb23cc9feb8367a749c952f0963691dac17f90680e95de49c9d48461052')
cumulative ranks 8498 89a3636ebebcbf1cbe37699ed4d07220c6d689e419f4ad7c58814701d0322a0b
(7, 10) 491 0 491
(7, 8) 505 0 505
(7, 11) 516 0 516
(3, 8) 616 0 616
selected pairs / dependent occurrences / dependent products / retained maximal / digest 4 0 0 1070 3025f97c4513c9f222ac2b71727b837d201cdef51c4a34563d3f13bf3347dc17
```

Remaining pair/product occurrences: 2128 (previously 2661). Next raw pair: (7, 10), 491 independent products. Certificates may cover several raw pairs.

Direct 63-gate synthesis on the same fixed prefix used pinned CaDiCaL 2.1.2, 90 seconds wall time, all 52 positives, negative seeds 1 and 2, operator and shared-guard bounds and at least 19 AND reads of wire 32. Actual verdict: UNKNOWN, 56 encoded rows, zero decoded candidates. The branch exclusions do not settle unrestricted size 63.

## Receiver-row reduction

For a set of rows with no pairwise exclusion between them, retain the untouched clauses. Each deleted row needs a legal label with no selected blocker outside the set. A private selector word can choose that label when its decoder takes only legal values and reaches every legal label. The equivalence holds separately for **every** assignment to the retained literals. The independent rows can be extended simultaneously. The kernel theorem proves the selector equivalence for arbitrary types and background constraints.

Checker at upstream `734e7aa09cc7aac777e03356057c243f61f3c493`, pinned Lean 4.36.0, plain-source and imports checks passed. Every source digest in the checker manifest was verified.

```text
ACCEPTED (check): PEqualNP.Research.PlaneReceiverIndependentProjection; axioms [Classical.choice, propext, Quot.sound]; kernel re-checked 1715 constants
```

The numerical encoder regenerates the three checkpoint-67 full-mask cores, chooses a compatible set of rows, checks their negatives and the entire input clause multiset by reconstruction, then introduces a private binary selector per deleted row. A balanced decision tree uses short prefixes for some labels. Every bit string was enumerated per row to check that it decodes uniquely. In 216 tiny graph/domain instances, exhaustive enumeration on all 531 retained assignments checked agreement between the input, factored constraint, and new CNF.

| Index | Rows projected | Boolean variables, old → new | DIMACS clauses, old → new | CaDiCaL, 60 s |
| --- | ---: | ---: | ---: | --- |
| 87 | 32 of 230 | 2479 → 2244 | 44062 → 44030 | UNKNOWN |
| 188 | 34 of 237 | 2679 → 2418 | 54347 → 54313 | UNKNOWN |
| 201 | 35 of 234 | 2622 → 2355 | 53656 → 53621 | UNKNOWN |

A separate 45-second tabu search on each original instance (seed = index, swap the selected label within a row) reached two remaining conflicting edges in each case; none is a coloring witness. The full 13-colorability questions remain unresolved.

```text
receiver-188 rows / projected rows / eliminated bits / kept bits / original clauses / kept clauses / reduced SHA256 237 34 391 2288 54347 41644 4b266d905f3ff51d9080902753f55129e4e838ba7c1e714b1001df0bb7f14d23
binary p cnf 2418 54313 9bfdb84206b84f601e27093efbf411987c130b89cfb18392d89869282a24c22e
receiver-201 rows / projected rows / eliminated bits / kept bits / original clauses / kept clauses / reduced SHA256 234 35 401 2221 53656 40124 874470c0cc492c86796bee1112492f19c0b0194bce7fe972cb1722c3388c050b
binary p cnf 2355 53621 35308efd210efa14804de6522efd1e8769351e2d674197cd9fa462a067443591
receiver-87 rows / projected rows / eliminated bits / kept bits / original clauses / kept clauses / reduced SHA256 230 32 358 2121 44062 32901 8a67ccc0ba0e6627f183fb1c44eaec41d93a8f0620995adbb1e9f4e007bb4075
binary p cnf 2244 44030 97d3fd03ebd6cea05af598f25ec6b53738a1b15ba65dacdd7df72ac26f4f630a
```

[One-file Lean commit](https://github.com/seankim96/pequalnp-proofs/commit/76b0b4316b2e3673e4e71ba74154709f05052d98) · [Compare to upstream](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-independent-projection). Research prepared off desk. The checker judged the stated research lemma in check mode.

## Reproduction

```sh
r=research/results
out=$(mktemp -d)
python research/order3_case35_h19_extend_census.py "$r/case35-h19-verified-ranks-69.json.gz" b22f38aab003b62dc2c4eef73faa2595ae5ef2fc302335c1dcc6ea3337c3fd91 70 --pair 8 11 --fresh --write-to "$out"
h=$(gzip -dc "$out/case35-h19-verified-ranks-70.json.gz" | sha256sum | cut -d' ' -f1)
python research/order3_case35_h19_dependency_census.py "$out/case35-h19-verified-ranks-70.json.gz" "$h" --fresh --include-independent
python research/order3_case35_receiver_list_core.py "$r/case35-fifth-receiver-list-cores-67.json" --dimacs "$out"
python research/order3_case35_independent_projection.py "$out"/receiver-*.cnf --emit "$out"
```

Copy the Lean source and its recorded statement into the indicated upstream checkout. Run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverIndependentProjection.lean research/statements/PlaneReceiverIndependentProjection.txt check` with the pinned Lake executable.
