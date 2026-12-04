# L-meta-2625 — Case 35, first OR rank 5, second OR rank 61

Resumed at `1d0aabac4d9b29e2fbdef8e99ac5dd36870c0984`. The project map dated 2026-12-04 20:20 UTC labels the unrestricted 63-gate question a conjecture. The standard desk returned no lease for L-meta-2625. Both upstream PRs #7762 and #8170 were merged. The account had no open upstream PRs.

## Fixed case and verdict

The prefix fixes 17 gates on 26 input bits. Case 35 has 19 total guard reads and a suffix allocation of 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. Operands of each of the first two ORs may use the guard mask. The remaining search permits arbitrary nonempty conjunctions and fan-out for free. Columns are ranked in increasing order of their truth word, using the 52 positive and 468 negative rows. The two fixed OR columns are OR(30,36) followed by OR(12,42). They leave a 45-wire bank and an allowance of 18 further ORs.

**Computationally excluded on all 520 rows** for this fixed case. The independent replay starts from the raw incidence patterns, regenerates the ordered OR columns by positive-support closure, and tests the single-pivot and joint-cover obstructions using a separate set-cover recurrence. No path remains under second rank 61.

| Next OR | Search nodes | Candidate columns | Surviving paths | Wall seconds allowed per node |
| --- | ---: | ---: | ---: | ---: |
| Third | 1 | 4,445 | 15 | 150 |
| Fourth | 15 | 69,074 | 2 | 120 |
| Fifth | 2 | 9,982 | 0 | 180 |

The last two paths, in second/third/fourth ranks, were (61,2782,4011) and (61,3770,2855). The fifth-OR pass completed on both. An expired search budget is UNKNOWN. There were no such jobs in the recorded continuation passes. The independent replay completed within its 420-second limit.

## Exact projected optimum checked by Lean

On the same 45 input wires, 18 ORs are necessary and sufficient for the 52 positives and the six negative rows indexed 46, 104, 106, 198, 199 and 224. The lower bound uses a 19-element positive packing at row 46. The matching circuit uses 18 ORs and three ANDs. A replay of all 468 negative rows verifies that this witness rejects precisely those six. It accepts the remaining 462 negative rows. The projection alone therefore cannot exclude an 18-OR continuation.

The one-file contribution is `lean/PEqualNP/Research/PlaneCase35First5Second61Optimum.lean`, prepared at `19277e84f6f56418d7e22c13f2695f6baeaf1c76` on upstream parent `e0ecc72998625783e3960d673e3dd62084e14524`. With the pinned Lean 4.36.0, the repository checker returned ACCEPTED (check), kernel re-checked 2,255 constants, and listed propext, Quot.sound and Classical.choice. File and source digests matched the manifest for one proof file and all 94 definition modules. This verdict applies to the six-negative projection. The full branch exclusion above is a finite computation. The unrestricted 63-gate lower bound remains open.

## First-rank frontier and next run

Across all 230 still-open second roots below first rank 5, four disjoint passes (three workers per pass, 150 seconds per root) inspected 986,055 third candidates and left 2,180 third paths. Twelve second roots closed immediately. Adding the rank-61 continuation and one signed transfer left 216 roots with 2,150 paths. The shared-OR repair search compared these paths against the 2,296 already closed second roots with the same first OR. It completed 4,902,890 queries within 420 seconds, supplied 15 signed witnesses and left 2,135 unmatched. The assembler checks each supplied replacement on the signed rows. Absence of a donor leaves a path open.

Resume at `case35-first5-frontier-206.json`: 216 second roots, 2,135 pending third paths. First pending path is (82,2700) under first rank 5. The parent ledger still identifies the current first rank among the 963 representatives remaining in the previous first-rank checkpoint. Twelve sampled third-job ledgers replayed byte-for-byte at the outcome-field level, including their choice and exclusion digests. All seven Case 35 regression tests passed.

From the repository root:

```sh
p=research/results
python research/order3_case35_first5_rank61_replay.py
python research/order3_case35_continuation_frontier.py "$p/case35-first5-seconds-205.json" "$p"/case35-first5-third-?-206.json "$p/case35-first5-r61-fourth-206.json" "$p/case35-first5-r61-fifth-206.json" | cmp - "$p/case35-first5-after-thirds-206.json"
python research/order3_case35_shared_or_repair.py "$p/case35-first5-after-thirds-206.json" | cmp - "$p/case35-first5-repair-206.json"
python research/order3_case35_continuation_frontier.py "$p/case35-first5-after-thirds-206.json" "$p/case35-first5-repair-206.json" | cmp - "$p/case35-first5-frontier-206.json"
PYTHONPATH=research python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35First5Second61Optimum.lean research/statements/PlaneCase35First5Second61Optimum.txt check
```
