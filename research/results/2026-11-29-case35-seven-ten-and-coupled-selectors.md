# Case 35: OR(7,10) and coupled receiver selectors

L-meta-2625, 2026-11-29, checkpoint 71. Based on fork commit `614cbfdaac87b69bf9af8347951f665bd77a82e5`. The public map generated at 2026-11-29T07:29:08.726Z labeled the unit a conjecture. The targeted desk returned no lease (not open). No lease was acquired, renewed or released. The author's four upstream PRs and the fork's 99 heads were inspected. PRs #7762 and #8170 were merged with accepted checker comments and no review requests for changes.

## Restricted OR branch

Case 35, the prefix through OR(39,40), AND(7,41), AND(3,15), OR(12,42), followed by OR(7,10). Fix exactly 19 ANDs reading wire 32, ten ordinary ANDs total and at most 19 suffix ORs. The parent frontier was 491 independent sixth-AND products, 275 maximal representatives, zero dependent products, decoded SHA-256 `9dd97eb23cc9feb8367a749c952f0963691dac17f90680e95de49c9d48461052`. The parent cumulative archive held 8498 ranks.

Grouped discovery used four processes, groups of four and bisection. The weighted stage on any remaining maximal products allowed 12 seconds per HiGHS objective and one thread. Only replayed integer witnesses whose suffix OR floor exceeds 19 count as exclusions. The first two blocks below give the grouped and weighted replays. The cumulative replay and independent fresh census follow.

```text
floor histogram [(20, 56), (21, 68)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
(7, 10) grouped [(20, 56), (21, 68)]
(7, 10) weighted []
closed 75 of 78; columns / previous donors / covered (2585, 1210, 1283)
successor (7, 8) 505 0 505 289 dd465dd0fb494b81b6d05834955ac572de1d11b0d0aa2547818704db93e661da
fresh (7, 10, 2720, 3700560, 343917, 0, 0, 0, 0, '', 'covered', 'ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544')
fresh (7, 8, 2720, 3700560, 343917, 505, 0, 0, 505, '', 'open', 'dd465dd0fb494b81b6d05834955ac572de1d11b0d0aa2547818704db93e661da')
cumulative ranks 8622 dfd0596090ad5decc3f74d827dc8de40977fb0cef5cb4f180f0aafc981e3b6f4
(7, 8) 505 0 505
(7, 11) 516 0 516
(3, 8) 616 0 616
selected pairs / dependent occurrences / dependent products / retained maximal / digest 3 0 0 795 49b18923e139630e5bbcd38a746e3ca198b0f162577f877f739b23fac72470cb
```

The total remaining multiplicity across raw pairs is 1637 (previously 2128). The smallest remaining raw pair is (7, 8) with 505 candidates. The separate direct 63-gate CEGIS run used pinned CaDiCaL 2.1.2, 90 seconds wall time, all positives, negative seeds 1 and 2, the operator and shared-guard bounds, and at least 19 AND reads of wire 32. Its actual output:

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(7,10) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
```

The unrestricted size-63 lower bound remains open.

## Binary encoding of interacting receiver rows

Checkpoint 70 replaced literals on an independent set of rows. The coupled-selector theorem permits replacement on every row simultaneously. Given a surjective decoder onto each nonempty palette, one legal literal per row can be chosen from any satisfying assignment. Every chosen pair obeys its binary incompatibility constraint. Conversely a compatible tuple of decoded words sets exactly those literals true. The Lean statement allows arbitrary relations on the two row-dependent label types.

Pinned Lean 4.36.0 and upstream checker at `104b818fb5a79d4e1c89c67b4eeef921f9e9fa51`. Plain-source and allowed-import checks passed and the full source manifest was checked against disk.

```text
ACCEPTED (check): PEqualNP.Research.PlaneReceiverCoupledSelectors; axioms [Classical.choice, propext, Quot.sound]; kernel re-checked 1715 constants
```

The numerical generator reconstructs each anchored DIMACS, uses a prefix tree surjective onto each palette, and forbids each incompatible pair by a clause on the concatenated selector paths. Every bit string for each row and every local word pair for each interacting pair of rows were enumerated, checking the generated clauses against the original incompatibilities. A separate exhaustive test checked all 512 conflict relations on two three-label rows, 8192 word assignments in total.

| Layout | One-hot variables | Checkpoint 70 variables | All-binary variables | Old clauses | All-binary clauses | SAT (120 s each) |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| 87 | 2479 | 2244 | 873 | 44062 | 43832 | UNKNOWN |
| 188 | 2679 | 2418 | 909 | 54347 | 54110 | UNKNOWN |
| 201 | 2622 | 2355 | 893 | 53656 | 53422 | UNKNOWN |

These are equisatisfiable encodings; no 13-coloring witness or refutation was obtained. Columns in the following output are original and new variables, original and new clauses, interacting row pairs, and SHA-256 of the generated DIMACS.

```text
receiver-87 2479 873 44062 43832 4720 a94401b10d97039f65857a24d52d82de9fd54bc95d9f7dc045b4509a81216689
receiver-188 2679 909 54347 54110 5275 dc9dd776e959f52d2d078e273091acd6451c2574d3bc3d0c509f92b70f3e1287
receiver-201 2622 893 53656 53422 5246 c514fd2d6a4985f75d308b31ae57e98f3897ab294e6e0cdaa29fed44d35a7346
```

[One-file Lean commit](https://github.com/seankim96/pequalnp-proofs/commit/1dd0763560afd4c69387e9485c9475297dd45aac) · [Compare to upstream](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-coupled-selectors).

## Reproduction

```sh
r=research/results
out=$(mktemp -d)
mkdir "$out/base" "$out/binary"
python research/order3_case35_h19_extend_census.py "$r/case35-h19-verified-ranks-70.json.gz" 89a3636ebebcbf1cbe37699ed4d07220c6d689e419f4ad7c58814701d0322a0b 71 --pair 7 10 --fresh --write-to "$out"
h=$(gzip -dc "$out/case35-h19-verified-ranks-71.json.gz" | sha256sum | cut -d' ' -f1)
python research/order3_case35_h19_dependency_census.py "$out/case35-h19-verified-ranks-71.json.gz" "$h" --fresh --include-independent
python research/order3_case35_receiver_list_core.py "$r/case35-fifth-receiver-list-cores-67.json" --dimacs "$out/base"
python research/order3_case35_coupled_selectors.py "$out/base" "$out/binary"
```

Copy the one-file module and recorded statement into the indicated upstream checkout. Run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverCoupledSelectors.lean research/statements/PlaneReceiverCoupledSelectors.txt check`.
