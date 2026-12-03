# Case 35 · individual first-OR exclusions and projected grants

L-meta-2625, 2026-12-03. Continue from c74bed8d60f8242240a92a852bc17839dbfc8d1f. Retain the seventeen-gate physical prefix, the nineteen guard reads, and the suffix allocation of seventeen guard-reading ANDs, ten ordinary ANDs and nineteen ORs. The test matrix has 52 positive and 468 negative rows. Charge the first suffix OR, then grant its representative output and all 43 prefix wires. Enlarge the remaining model to arbitrary free ANDs and arbitrary wire reuse with at most eighteen more ORs. The [project map](https://data.pequalnp.com/data/map/overview.bc2d95d8f8f3.json) still labels the unrestricted question a conjecture. The desk had set aside this unit and already had three live reductions. No lease was taken. No open upstream PR by seankim96 was found, and #7762 and #8170 had merged.

**Verdict.** In this nineteen-OR split, 257 previously unresolved representatives are excluded. The sufficient frontier shrinks from 2,553 to 2,296. All 256 individual searches were independently replayed to an empty frontier. Four first replays timed out (UNKNOWN); retries with 90 s per pass finished for indices 38, 114, 133 and 149. An additional representative, 2228, is excluded by the twelve-negative-row projection. These are finite enumerations for a restricted branch. Neither a 63-gate witness nor an unrestricted lower bound follows. Resume at index **263** in the remaining list.

## Individual searches

Take the first 256 indices in the previous checkpoint's ordered list of 2,553 unresolved representatives. For each individual, retain all 520 test rows. Use the signed-dominance reduction and the pivot-false cover test from checkpoints 160 and 161. Search to depth five with a 24-second wall budget per representative, then independently recompute each exclusion with a separate 24-second budget. The second algorithm forms the complete nonzero-positive intersection closure rather than grouping terms by positive support; it recomputes cover sizes on each enlarged bank. Both methods use the same signed-dominance and cover specification. The two counts must agree at every level for an index to be removed. The checkpoint stores these counts, all classifications and the exact complement of the excluded indices.

## Projected-grant theorem

For any finite wire bank, finite target family, and selected negative rows, characterize which synthetic grants can realize all targets in signed order. Realization here allows a different conjunction of the grant with selected physical wires for each target; the grant occurs in each conjunction. On a positive row the least grant must be true if any target is true. On a negative row it may be true exactly when every target whose physical carriers are all true there is also true there. A carrier is a physical wire containing the target's entire positive support. The theorem gives both directions: feasibility forces these row conditions, and conjoining all carriers with a grant satisfying the conditions realizes each target. It imposes no limit on the number of free ANDs.

## Numerical projection check

For representative 1, construct the singleton synthetic grant by the checkpoint-161 algorithm. On just the 36 highest-ranked negative rows (ties by row index) and all 52 positives, the search with a 90-second budget terminates at successive counts 91, 374, 245, 20, 0. A separate 90-second direct replay gives 91, 736, 635, 63, 0 raw admissible extensions before dominance. All five pruned counts agree. This projection covers fifteen parent representatives; fourteen already belonged to the previous exclusion. A 52-row run also finished. The 8-, 16- and 24-row ranked projections timed out at 90 seconds (UNKNOWN). For the full rows, synthetic seed-1 groups of 32 and 96 timed out at 75 seconds; the size-192 job ended with signal 9 (exit 137). All three have verdict UNKNOWN. A timed-out enlarged model gives no verdict about the physical model.

A deletion pass tested each of the 36 negative rows once in descending index order, with eight seconds and five additional ORs per trial. Dropped 24 rows after complete exclusions, retaining twelve on UNKNOWN. The final twelve rows are 41, 46, 48, 197, 198, 204, 213, 232, 241, 244, 270 and 377 (zero-based negative indices). From the singleton grant, the primary and direct enumerations both give 91, 557, 607, 82, 0 surviving banks. The direct raw extension counts are 91, 1102, 1661, 264, 0. Both final checks completed within 90 s. Checking every parent representative against the projected bank supplies 27 indices, including the previously unresolved 1 and 2228. Recomputed supply by intersecting every bank wire containing each target's positive support and testing the twelve negative bits. This agrees with direct enumeration of all canonical conjunctions. The certificate makes no claim that twelve rows are minimal.

## Reproduction

From the fork root, use the Python environment of checkpoint 161. Use the pinned upstream checkout and project checker for the one-file Lean proof with its separate statement fixture.

```bash
export OPENBLAS_NUM_THREADS=1
r=research/results
python research/order3_case35_first_or_batch.py "$r/case35-joint-first-or-frontier-161.json.gz" --limit 256 --workers 7 --depth 5 --seconds 24
python research/order3_case35_joint_grant.py 1 1 /tmp/seed1.gz
timeout 90s python research/order3_case35_projected_grant.py /tmp/seed1.gz 36
python research/order3_case35_first_or_batch.py "$r/case35-joint-first-or-frontier-161.json.gz" --indices 38 114 133 149 --seconds 90 --depth 5 --workers 2
rows="41 46 48 197 198 204 213 232 241 244 270 377"
timeout 90s python research/order3_case35_projected_grant.py /tmp/seed1.gz --keep-rows $rows --depth 5
timeout 90s python research/order3_case35_grant_replay.py 0 --archive /tmp/seed1.gz --depth 5 --workers 2 --rows $rows
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneProjectedJointGrant.lean research/statements/PlaneProjectedJointGrant.txt check
```

## Checker and handoff

Lean 4.36.0 and the project checker returned `ACCEPTED (check)` for PlaneProjectedJointGrant, with `axioms []` and 2,152 kernel-rechecked constants. Verified the proof digest and all 94 definition-source hashes against the reviewed source and upstream 53bdcc9f5dead827321c9f8e1913d7b13b55ef0d. An earlier verifier process exited 137. An intermediate fixture used a generated match helper that the checker rejected; the final fixture uses the pinned Sum.elim and passed. The Lean result characterizes grant feasibility. Python verified the numerical exclusions independently of that theorem.

The [one-file fork contribution](https://github.com/seankim96/pequalnp-proofs/commit/e415ace420946421b9cb30d2841d01f759f36865) is ready for comparison. The compact ledger in this directory, `case35-first-or-batch-162.json.gz`, stores the original and retry verdicts and the final projected row and index lists. Pass it as the parent to the batch driver to continue.
