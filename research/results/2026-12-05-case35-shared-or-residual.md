# L-meta-2625 — Completing the right operand of a shared OR

Resumed from `a0b8257429f1feb2aeedd1df1f3d55b1b9b3b362`. The project maps generated on 2026-12-04 at 19:54 and 20:15 UTC both listed the unrestricted 63-gate question as a conjecture. The standard desk returned no lease for this assignment. The author's upstream PRs #7762 and #8170 were merged, with no changes requested and no open upstream PRs.

## Search result

Every one of the 2,516 ordered second-OR columns below first rank 3 has now been excluded. The fixed prefix and gate allocation with first OR (30,31) are computationally excluded. The first-rank ledger retains 963 representatives and begins with first rank 5 (OR(30,36)). The direct second-OR census there excluded 2,282 of 2,512 and left 230, starting at second rank 61.

At first rank 3, second rank 596 is OR(15,42). It produced 4,029 canonical third choices, of which 11 survived. The 46,047 fourth choices at those 11 nodes left two paths. All 8,558 fifth choices on those two paths were excluded. All 25 second ranks in this initial batch were closed by continuations.

The Case 35 prefix fixes 17 physical gates. The target has 19 total guard reads and a suffix of 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. The first two OR operands may each use a guard mask. After the second OR all nonempty conjunctions and arbitrary fan-out are free. Tests use 52 positives followed by 468 negatives. Ranks refer to distinct 520-bit truth columns sorted in increasing order, locally at each parent. The [previous checkpoint](2026-12-05-case35-shared-grant-interval.md) had 202 open second ranks under OR(30,31).

## What Lean checked

Use one additional OR whose two operands are nonempty conjunctions from a donor bank. Several target columns must each be reproducible up to signed domination by a nonempty conjunction of the bank and that shared OR. Given the left operand, require the right operand to cover the still-uncovered forced positives. Choose **all** base factors true on those residual rows. Substitution is possible exactly when some legal left operand makes this right factor set nonempty and both operands reject every forced negative. This also covers empty residual sets and banks without usable factors. The forward proof enlarges an arbitrary right factor list, which preserves rejection on the forced negatives. The reverse proof uses the constructed right operand and the shared-wire interval theorem.

The repository checker with pinned Lean 4.36.0 returned **ACCEPTED (check)** for `PEqualNP.Research.PlaneSharedOrResidual`. The kernel rechecked 2,149 constants. The source and all 94 definition-module hashes matched the manifest at upstream `37aeda8f2971db247fc43533f03fa7918f471167`. The fetched one-file fork branch matched the checked source. The theorem is a supporting substitution equivalence. The desk did not offer this unit as a cut. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/37aeda8f2971db247fc43533f03fa7918f471167...seankim96:research/l-meta-2625-shared-or-residual).

## Applying substitutions

Suppose a circuit succeeds after paying for its first, second and third ORs. A closed second-OR bank with the same first OR can pay for one additional OR and feed its two replacement target signals to that 17-OR tail. Signed domination preserves success row by row. This would give a solution with 18 further ORs at a previously closed second root. Each certificate stores its donor rank, the two nonempty factor lists defining the added OR, and the factors supplying each target.

* On the initial 25 roots, the shared OR substituted for 55 of 147 surviving third paths using the 2,314 previously excluded second roots. All 147 paths were also checked by fourth-level enumeration. These exclusions overlap.
* Across the other 177 roots, the direct third pass left 963 paths. After joint assembly the open set had 173 second roots. The larger donor search excluded 387 paths and found no qualifying donor for 576. A separate search in individually closed third choices of the open second banks supplied zero extra exclusions. After signed transfers, 89 second roots and 576 paths remained.
* Direct comparison of the remaining two-grant banks gave 192 third-path representatives. Each of the other 384 paths has an explicit nonempty-meet witness into a representative. Such a path may be dropped only when that representative has no remaining continuation. The final assembler enforces this condition.

| Next OR | Completed nodes | Candidate edges | Surviving edges | Timeout attempts |
| --- | ---: | ---: | ---: | ---: |
| 3 | 202 | 831,905 | 1,110 | 0 |
| 4 | 339 | 1,452,717 | 67 | 0 |
| 5 | 67 | 298,127 | 0 | 0 |

Continuation nodes had a 120-second wall limit in the initial passes and 150 seconds in the representative passes. The first-rank-5 second census had a 300-second wall cap and reproduced byte for byte. The first passes used four workers per batch and the four disjoint representative batches used three each. A timeout is UNKNOWN and leaves its path open. The two broad closed-second searches each had a 600-second process cap. The closed-third comparison had 400 seconds. All three completed. NO_DONOR means the specified donor menu failed to supply a witness. Edge counts are local to this restricted circuit family. Only the substitution theorem has a Lean kernel verdict.

## Independent checks

The replay reconstructs the physical prefix from raw input rows, builds the nonempty meet closure at target roots, and evaluates every signed witness on all 520 rows. For all 92 and 576 missing witnesses in the two closed-second searches, an independent pair enumeration checks every pair of safe positive supports, without residual completion (420 seconds per full replay). The 384 conditional witnesses were also checked on the raw rows. Deleting the right operand of a certified substitution made the audit fail. All seven Case 35 regression tests passed, including the new residual test on 2,176 small instances.

Rebuilding checkpoints 203 and 204, both intermediate 205 frontiers and the final empty 205 frontier from their respective ledgers reproduced the original bytes. Each frontier records its input hashes and order. Rebuild each checkpoint from the preceding one and the remaining source names in its `input_sha256` map. Representative selection and each stage's time budget are in the job ledgers.

```sh
p=research/results
python research/order3_case35_shared_or_repair.py "$p/case35-first3-frontier-204.json" "$p/case35-first3-thirds-205.json" | cmp - "$p/case35-first3-repair-205.json"
python research/order3_case35_shared_or_repair.py "$p/case35-first3-before-repair-205.json" | cmp - "$p/case35-first3-wide-repair-205.json"
for ledger in "$p/case35-first3-repair-205.json" "$p/case35-first3-wide-repair-205.json"
do
  python research/order3_case35_repair_audit.py "$ledger" --exhaustive
done
python research/order3_case35_third_representatives.py "$p/case35-first3-after-repair-205.json" | cmp - "$p/case35-first3-third-reps-205.json"
python research/order3_case35_completed_first.py "$p/case35-twenty-or-first-frontier-203.json" "$p/case35-first3-frontier-205.json" | cmp - "$p/case35-twenty-or-first-frontier-205.json"
timeout 300 python research/order3_case35_first_rank_seconds.py 5 | cmp - "$p/case35-first5-seconds-205.json"
PYTHONPATH=research python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSharedOrResidual.lean research/statements/PlaneSharedOrResidual.txt check
```
