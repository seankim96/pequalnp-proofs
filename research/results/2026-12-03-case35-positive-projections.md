# Case 35 · projecting the positive flags

L-meta-2625. Parent f8c80eb9f468b29ed1475a708d7c82d30b52f9ad. The [project map](https://data.pequalnp.com/data/map/overview.ace4dcf752dd.json) at 04:35 UTC still listed this unit as a conjecture. The desk reported set_aside, three live reductions, no open PR and no withdrawn exact unit. No lease taken or changed. Reviewed 210 fork heads. No open PR by seankim96, and merged #7762 and #8170 have no outstanding review request.

## Restricted model

The seventeen fixed case-35 gates leave 43 physical wires. Keep nineteen guard reads overall and the 46-gate suffix allocation of seventeen guard-reading ANDs, ten ordinary ANDs and nineteen ORs. Grant arbitrary ANDs and unlimited reuse. Charge one OR for the first suffix representative, leaving eighteen more ORs. The parent list contained 2,296 unresolved first-OR representatives. The original assignment asks about unrestricted circuits of at most 63 gates.

A positive-row projection can remove many first-OR representatives together. Omit selected positive flags, optionally restrict negatives, and grant the physical prefix a free constant-false wire. For each parent representative z, intersect all bank wires true on every retained flag where z is true. Check that this nonempty conjunction adds no true negative where z was false. It then dominates z on all retained tests. This condition includes replacing z by false when it hits no retained flags. Any physical continuation would give a solution from this enlarged bank with at most eighteen more ORs. An empty search frontier therefore excludes every supplied z simultaneously. A target must pass all original rows, so discarding rows is sound for exclusion.

The cover engine represents a deleted positive position by duplicating a retained position. All subsequent ANDs and ORs preserve equality of these duplicate rows. As a separate check of which representatives are supplied, enumerate all nonempty conjunctions of bank wires up to their projected truth columns, including zero, directly on the retained bits without duplicates. The two lists of supplied indices agree for every projection credited here. The direct search independently regenerates all positive-support conjunctions and pivot covers at each augmented bank. Both searches share the pivot-cover bound and signed dominance. We credit a projection only when both runs reach an empty frontier with the same counts at each depth.

## Reproduction

Run the following from the fork root. Every entry in the compact ledger records the decimal positive omission mask, explicit zero-based negative indices, all supplied parent indices, and the primary and direct counts. Rows with fewer than 468 negative indices use the top-ranked subset selected by the engine. A larger OR search depth is not required after a frontier is empty.

```bash
export OPENBLAS_NUM_THREADS=1
r=research/results
python research/order3_case35_first_or_batch.py "$r/case35-first-or-batch-162.json.gz" --limit 192 --depth 5 --workers 5 --seconds 28
python research/order3_case35_positive_projection.py 353016995651585 --depth 6 --rank-count 60
python research/order3_case35_positive_projection.py 353016995651585 --depth 6 --rank-count 60 --direct --workers 3
```

## Results and limits

Of the 2,296 indices open at the parent checkpoint, 1,279 were excluded in this run. The 288 individual searches and the six projections overlap. After crediting the individual searches first, the projections supplied 991 further exclusions. Across all checkpoints 1,888 of 2,905 representatives have now been excluded. The archive lists the remaining 1,017 in order, starting at index 614.

| Omitted positive mask | Positive / negative rows retained | Supplied among all 2,905 | Newly counted after preceding rows and individuals | Frontier sizes in both searches |
| --- | --- | ---: | ---: | --- |
| 353016995651585 | 40 / 468 | 645 | 433 | 103, 1076, 2236, 135, 0 |
| 22540542026816 | 44 / 468 | 438 | 251 | 146, 255, 17, 0 |
| 1130882153317379 | 42 / 468 | 443 | 124 | 163, 219, 22, 0 |
| 1271070003311233 | 40 / 468 | 643 | 152 | 162, 2360, 5667, 807, 0 |
| 1407452931163841 | 40 / 468 | 644 | 31 | 116, 565, 395, 4, 0 |
| 353016995651585 | 40 / 60 | 657 | 0 | 102, 1062, 2352, 1105, 28, 0 |

Individual search limits were depth 5 and 28 seconds per pass for the first 192 indices (five workers), then depth 5 and 24 seconds per pass for the explicit 96-index selection (four workers). Two replays, 474 and 477, timed out at 24 seconds. Their initial outcomes remain UNKNOWN in the ledger. Fresh 90-second runs with two workers closed both with matching frontiers of (134, 231, 13, 0) and (186, 321, 15, 0), respectively. To repeat an individual search, pass its zero-based index with `--indices` to the batch driver.

All five full-negative projections had limits of 75 seconds for the primary run and 300 seconds for direct replay. The 100-row projection had limits of 60 and 240 seconds respectively. Selecting only 24 ranked negatives instead gave UNKNOWN at 60 seconds. Full-negative masks 4227656568537120, 565149031223712, 565149032534432, 1407727811176129, and 322514129527909 also gave UNKNOWN at 75 seconds. An exploratory mask derived from representative 1500 timed out at 55 seconds. No exclusion was credited to a timeout. The compact 100-row projection independently excludes 657 representatives on this prefix even though its marginal count in the table is zero.

## Formal statements

The two one-file contributions use the same upstream base bfe7420daa82aef661adcdde842440cc299c5704. With the corresponding statement file from this checkpoint, run from the repository root:

```bash
for n in PlaneFreeAndNormalForm PlaneCircuitFreeAndBudget
do
  node tools/check-lean.mjs "lean/PEqualNP/Research/$n.lean" "research/statements/$n.txt" check || exit 1
done
```

The normal-form theorem compiles every legal binary AND/OR network into an explicit list with one instruction per OR, followed by an output conjunction. The native budget theorem applies directly to the project's `Monotone2 C`. For every input length n there is a single bank of exactly as many OR extensions as the original circuit has OR gates. Each extension joins at most two free conjunctions. One final conjunction computes `C.eval` for every input of length n. The native model supports empty fan-in and default-false reads. The theorem does not constrain the total number of AND gates in the relaxation. These are OR-budget reductions. The finite frontier and the enumeration of supplied indices above were checked by Python, outside the Lean kernel. The unrestricted 63-gate existence question remains open.

Both checks returned **ACCEPTED (check)** with the pinned Lean 4.36.0:

| Fork contribution commit | Theorem | Kernel rechecked | Axioms reported |
| --- | --- | ---: | --- |
| [d947e9e](https://github.com/seankim96/pequalnp-proofs/commit/d947e9e9e86de3604adc00416c906bd50d106b9d) | PlaneFreeAndNormalForm | 2,167 constants | propext, Quot.sound |
| [069a4d0](https://github.com/seankim96/pequalnp-proofs/commit/069a4d0983f2fd3cc94160dbb2e1b007c119d8cf) | PlaneCircuitFreeAndBudget | 2,170 constants | propext, Quot.sound, Classical.choice |

For each manifest the single research-module hash matches the committed source and all 94 definition-file hashes match the upstream base. These are check-mode verdicts on the two statements in this checkpoint. No upstream verdict on L-meta-2625 or new pull request is recorded. Gzip ledger SHA-256: 8582163584b6322da7737b8b49e68157904a44a1f11572da7df484f551cd918e.
