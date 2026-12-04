# L-meta-2625 · Case 35 · 20 suffix ORs after a fixed 17-gate prefix

Starting fork commit `b00e9774b9de2c5732efca10487279967bd2d650`. Fix the first suffix OR to OR(28,34). Of 2,515 second truth columns the previous checkpoint excluded 1,346. The joint-cover pass excludes another 940. A deeper exhaustive pass excludes second rank 53. **228 second columns remain**, starting at zero-based rank 71. The [frontier](case35-twenty-or-frontier-197.json) lists them and identifies the evidence by digest.

## Scope and reasoning

The original allocation has 19 total reads of guard wire 32 by AND gates. After the fixed prefix, 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs remain. The first two non-guard operations are ORs in this allocation. Their physical operands can be masked with the guard. After fixing them, grant arbitrary conjunctions, sharing and fan-out, and count only further ORs. The full test bank has 52 positive rows and 468 negative rows. The unrestricted circuit question remains open.

At a negative pivot, the minimum cover counts pivot-false input wires whose union contains every positive. A pivot-false conjunction has a pivot-false factor. An OR can lower this minimum by at most one, and a pivot-true OR cannot lower it. When the minimum equals the residual OR budget plus one, every remaining OR must be false there. All remaining OR operands are then false at every such tight pivot. Pulling a final cover backwards over an OR replaces all terms using it with its two operands, increasing the count by at most one. This gives a joint limit of 19 after the second OR. References and the abstract backward-cover theorem are in the [simultaneous-pivot record](2026-12-03-case35-simultaneous-pivots.md).

For 835 second columns the joint minimum is 22, for 96 it is 21, and for nine it is 20. Another 125 attain 19 and 104 have no tight pivot. Two independent algorithms recomputed the minima: one groups realizable conjunctions by positive support and solves set cover, the other chooses a false factor per tight pivot and solves the resulting cover in a different flag order. The second-column census and its replay each had a 120-second wall limit. Both completed.

Second rank 3 is OR(30,31), truth column 0xf. It requires 22 terms simultaneously at negative rows 46, 48, 198, 200, 377 and 379. An earlier one-OR saving already covered 117 of its 4,040 third-OR envelopes; those 117 are recorded for reproducibility and add zero to the 940. Its row-by-row witness replay completed within 60 seconds.

## Completion of second rank 53

Here the second OR is OR(12,42). The depth-four projection onto all positives and ten negatives timed out in its first 45-second phase. Its recorded verdict is UNKNOWN. An independent exhaustive computation on the full row set resolves this branch. At every node, canonical operands dominate every conjunction with the same positive support and are themselves realizable. Sorted pairwise unions of these operands include an optimistic representative for each next OR. A maximum single-row cover greater than one ensures a separator must reach that next OR. At each level exclude a candidate when a single-row or simultaneous tight-row cover exceeds one plus the remaining OR budget. The count checks include independent recurrences for joint exclusions and direct single-row recomputation for single exclusions.

| Gate chosen after the prefix | ORs left after choice | Choices across surviving parents | Choices left |
| --- | ---: | ---: | ---: |
| Third OR | 17 | 4,371 | 15 |
| Fourth OR | 16 | 67,947 | 2 |
| Fifth OR | 15 | 9,826 | 0 |

The fourth-OR survivors have (third,fourth) ranks (2722,3942) and (3702,2794). Each had 4,913 fifth choices. Counts in the table sum over parents, including possible overlap between different parents. Only the second-rank case itself contributes one additional exclusion to the top frontier. The third census had 180 seconds. Fourth jobs had 120 seconds per third rank with three workers. Final jobs had 90 seconds per path. All completed. The independent signed substitution below and the computational cover exclusions have different verification scopes.

## Checked Lean theorem

`PEqualNP.Research.PlaneSignedBankSubstitution` takes an arbitrary monotone fan-in-two prefix and suffix with potentially different input widths. It selects prefix wires via one fixed map and compiles the suffix against them. If on a row every selected wire preserves agreement with the target label, the compiled circuit preserves a correct output on that row. Its ordered operation list is exactly the prefix operations followed by the suffix operations. In particular, conjunction-only preprocessing adds zero ORs. This is a reusable substitution lemma on actual repository circuits.

Pinned Lean 4.36.0 and the repository checker gave **ACCEPTED (check)** for the statement in this checkpoint. The kernel rechecked 2,178 constants. The manifest hashes matched the file and all 94 definition modules at upstream `36c174a5a1240ca2c878c5c2423ee58eca586d39`. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/36c174a5a1240ca2c878c5c2423ee58eca586d39...seankim96:research/l-meta-2625-signed-bank-substitution).

The project map still marks the assignment as a conjecture. The desk returned no lease for this assignment and lists three live reductions. The exact unit asks for a circuit witness, so this supporting theorem is on the fork. Both upstream PRs 7762 and 8170 were merged, with no outstanding requested changes. The account had zero open upstream PRs.

## Reproduction

Run from the research branch root:

```sh
python research/order3_case35_twenty_or_joint_cover.py --verify research/results/case35-twenty-or-joint-197.json.gz
python research/order3_case35_rank3_third_or.py --verify research/results/case35-second-rank3-third-or-197.json.gz
python research/order3_case35_rank53_third_cover.py --verify research/results/case35-rank53-third-cover-197.json.gz
python research/order3_case35_rank53_fourth_batch.py --verify research/results/case35-rank53-fourth-batch-197.json.gz
python research/order3_case35_rank53_final_cover.py --verify research/results/case35-rank53-final-cover-197.json.gz
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSignedBankSubstitution.lean research/statements/PlaneSignedBankSubstitution.txt check
```
