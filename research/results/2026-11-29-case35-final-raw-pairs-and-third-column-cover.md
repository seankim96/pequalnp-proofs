# Case 35: remaining raw point pairs and the third-OR dominance cover

L-meta-2625, checkpoint 72, 2026-11-29. Continue commit `85d4171cc4ad34e7d43adae16881e6da11d5b372`. The project map generated at 08:26:28 UTC still recorded a conjecture; the targeted desk returned no lease (not open). No lease was acquired, renewed or released. Reviewed the four authored upstream PRs and the fork's 100 heads. Both #7762 and #8170 were merged, with acceptance comments and no changes requested.

## Sixth ordinary AND under a fixed raw third OR

Use the case-35 prefix through OR(39,40), AND(7,41), AND(3,15), OR(12,42), then fix the next raw OR to the indicated point pair. Exactly 19 ANDs read wire 32; there are ten ordinary ANDs in total and at most 19 suffix OR gates. Starting rank archive: 8,622 ranks, decompressed SHA-256 `dfd0596090ad5decc3f74d827dc8de40977fb0cef5cb4f180f0aafc981e3b6f4`. Each target began with the exact checkpoint-71 survivors, all independent sixth-AND products.

Each raw pair's search used four workers with groups of four maximal representatives and recursive bisection. Weighted discovery used one thread and at most 12 seconds per MILP objective where survivors remained. An integer witness had to replay at its claimed floor before it contributed an exclusion. Fresh enumeration covers the independent and dependent cases for each row.

| Raw pair | Starting products | Floor 20 witnesses | Floor 21 witnesses | Remaining union |
| --- | ---: | ---: | ---: | ---: |
| (7,8) | 505 | 59 | 74 | 0 |
| (7,11) | 516 | 55 | 77 | 0 |
| (3,8) | 616 | 69 | 70 | 0 |

```text
(7, 8) grouped [(20, 59), (21, 74)]
(7, 8) weighted []
(7, 11) grouped [(20, 55), (21, 77)]
(7, 11) weighted []
(3, 8) grouped [(20, 58), (21, 69)]
(3, 8) weighted [(20, 11), (21, 1)]
closed 78 of 78; columns / previous donors / covered (2585, 1210, 1286)
fresh (7, 8, 2720, 3700560, 343917, 0, 0, 0, 0, '', 'covered', 'ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544')
fresh (7, 11, 2720, 3700560, 343917, 0, 0, 0, 0, '', 'covered', 'ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544')
fresh (3, 8, 2717, 3692403, 343356, 0, 0, 0, 0, '', 'covered', 'ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544')
cumulative ranks 9026 50253122748d8e5528cdebc3b90fb687c7d372c96180a9dbccbd4e1236053e86
```

Direct size-63 SAT synthesis, 90 seconds wall time, pinned CaDiCaL 2.1.2, fixed OR(7,8) prefix, all 52 positives, negative seeds 1 and 2, operator and shared-guard bounds, minimum 19 guard reads. Actual output:

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(7,8) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
```

The unrestricted 63-gate question remains open.

## Continuation beyond raw point pairs

A truth column dominates another if it keeps every correct labeled row of that column correct. The checked theorem proves that a family covers the candidates by signed dominance exactly when it retains the existence of a successful candidate for **every rowwise monotone unary continuation**. Necessity uses a continuation that passes its input bit precisely on the rows where the given candidate is correct, and emits the required label elsewhere. Such a row-dependent continuation need not be implementable by the circuit budget. Thus minimality is relative to this dominance criterion.

For the full universe of 2,585 guard-normalized third-OR truth columns, remove outputs already supplied by earlier physical wires or a closed raw pair. The remaining maximal elements under signed dominance suffice as representative **preloaded columns** for the fixed suffix. The script checks each assignment to a representative a second way, by complementing negative bits and using subset inclusion. These reductions concern the column-level search; they do not assert that a masked operand is already available as a physical wire in every circuit. The number of representatives is a remaining set of obligations, not an additional lower bound.

```text
common independent pairs 3342405
all / uncovered / maximal 2585 1299 912
next operands / guard mask / dominated residual columns 19 36 1 62
fourth OR columns / dependent pairs / surviving triples / independent / dependent / maximal / sha256 2646 331099 99 268 43 105 6ffe10cfbcdb320f85232eef91a5c9c5b071ceb4a9b5027377d1496e6b08f696
```

The selected representative is identified by two wire indices and a guard mask (bit 0 masks the first operand, bit 1 the second). Its frontier is serialized for the next run; a case in that frontier is still undecided. For a masked pair, verify coverage with `supply_test(ranks, partner, point, mask)`; pass the new `--mask 1` flag to the grouped verifier for a guarded first operand.

## First non-raw branch

Also tested (wire 19 AND guard 32) OR wire 36. Initial discovery used checkpoint 71, with 268 independent and 43 dependent candidates and 105 maximal representatives (the two families can overlap). The input was enumerated with the full checked pools and written separately. Grouped and weighted search budgets followed the raw runs above. Their two integer replays, followed by fresh enumeration against the checkpoint-72 combined rank archive and the resulting next frontier:

```text
floor histogram [(20, 29), (21, 17)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
postmask ranks / digest 9072 504714425b18944f4aced07bfbca522e05780c9f6879433b921862f57382c98d
common independent pairs 3342405
re-enumerated masked (19,36,1) independent / dependent 0 0
all / uncovered / maximal 2585 1237 911
next operands / guard mask / dominated residual columns 14 19 3 26
fourth OR columns / dependent pairs / surviving triples / independent / dependent / maximal / sha256 2649 329697 126 273 94 107 fbad70419ecf3c80ba5b537df37af371e283a9d61419db8216194768979f283a
```

The three raw cases close all 1,637 prior pair/product occurrences using 404 certificates. The additional 46 masked witnesses close 296 distinct products and cover 62 third columns by signed dominance. In total 1,348 of 2,585 third columns are now covered. Among the remaining 1,237 columns there are 911 maximal representatives. Next is (wire 14 AND guard 32) OR (wire 19 AND guard 32), with 278 distinct products (107 maximal).

Continue with the **postmask** archive and the **postmask-frontier** from the last block. Additional masked-column coverage is credited only if no independent or dependent product survives fresh enumeration.

Pinned Lean 4.36.0, upstream `4b99c090e11974d4681157a7cd7cef95e543f879`. Source and import checks passed; every module digest in the checker manifest matched the corresponding source file.

```text
ACCEPTED (check): PEqualNP.Research.PlaneThirdColumnUniversalCover; axioms [propext]; kernel re-checked 1715 constants
```

[One-file checked commit](https://github.com/seankim96/pequalnp-proofs/commit/d2d5f5d01acfc6d75f3b66e1409d2dea608a14ac) · [Compare against upstream](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-third-column-cover).

## Replay

```sh
r=research/results
out=$(mktemp -d)
python research/order3_case35_h19_extend_census.py "$r/case35-h19-verified-ranks-71.json.gz" dfd0596090ad5decc3f74d827dc8de40977fb0cef5cb4f180f0aafc981e3b6f4 72 --pair 7 8 --pair 7 11 --pair 3 8 --fresh --write-to "$out"
h=$(gzip -dc "$out/case35-h19-verified-ranks-72.json.gz" | sha256sum | cut -d' ' -f1)
python research/order3_case35_third_column_cover.py "$out/case35-h19-verified-ranks-72.json.gz" "$h" "$out"
python research/order3_case35_third_column_cover.py "$out/case35-h19-verified-ranks-72.json.gz" "$h" "$out" --masked-ledger "$r/case35-h19-19-36-mask1-grouped-72.jsonl.gz" --masked-ledger "$r/case35-h19-19-36-mask1-weighted-72.jsonl.gz"
```

Copy the Lean module and recorded statement into the indicated upstream checkout, then run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneThirdColumnUniversalCover.lean research/statements/PlaneThirdColumnUniversalCover.txt check` with the pinned toolchain.
