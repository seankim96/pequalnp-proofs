# L-meta-2625 · Eight fourth-OR exclusions at (14,171)

Checkpoint parent df105e2cb8b54961ac48fbe6f1c0d24dd96f8fa7. The [01:29 KST project export](https://data.pequalnp.com/data/map/program/meta_complexity.08605d0b90d5.json) on December 6 lists 2625 as a conjecture. The desk paused new standard assignments and reported zero held leases. Both #7762 and #8170 were already accepted and merged, with no outstanding review requests. The fork had 271 research branch refs and the account had zero open upstream PRs.

## Scope and verdict

Fix Case 35's 17-gate prefix, 19 total guard reads, and suffix inventory of 20 OR gates, 17 guard-reading AND gates and 9 ordinary AND gates. The first two OR choices (zero-based ranks 14,171) are 36 OR 37 and 8 OR 42. All eight third-OR representatives below had zero surviving fourth choices. Candidate counts refer to each canonical menu separately.

| Third rank | Fourth choices | Evasion CNF variables | Clauses | Verified verdict |
|---:|---:|---:|---:|---|
| 2708 | 4448 | 6021 | 59284 | UNSAT, LRAT verified |
| 2715 | 4448 | 4960 | 54303 | UNSAT, LRAT verified |
| 3001 | 4448 | 6822 | 62905 | UNSAT, LRAT verified |
| 3060 | 4450 | 5886 | 58588 | UNSAT, LRAT verified |
| 3067 | 4451 | 5248 | 55501 | UNSAT, LRAT verified |
| 3074 | 4450 | 6821 | 62734 | UNSAT, LRAT verified |
| 3075 | 4626 | 7789 | 67265 | UNSAT, LRAT verified |
| 3215 | 4450 | 6042 | 59232 | UNSAT, LRAT verified |

The two independent passes produced identical enumeration and proof ledgers. Enumeration budget was 150 seconds per node (four workers), packing search 10,000 nodes per clique, CaDiCaL 120 seconds per query and Lean Std LRAT replay 90 seconds per certificate. No query timed out. The solver wrapper records a timeout as UNKNOWN. The frontier now contains 2,087 paths over 228 second ranks, represented by 840 representatives and 1,247 conditional transfers. Next representative: (14,171,3222).

## Why 26 wires are necessary at rank 2708

The third OR at rank 2708 joins wires 12 and 13. On the resulting bank of 46 wires, choose 26 positive/negative row pairs. Their nonempty directional difference masks are pairwise disjoint. On each pair, a monotone separator must retain a wire where the positive row is true and the negative row false. The proof picks such a coordinate per pair and proves that this map into the selected wires is injective. The Lean statement contains the actual witness words. The replay links them to the 52 positive and 468 negative inputs and tests the matching upper bound: retaining the 26 original wires meets every one of the 24,336 directional differences. The upward closure of the projected positives therefore separates the rows. This determines minimum support for unrestricted-size monotone separation on this bank. The unrestricted 63-gate question remains open.

## Replay

From the research branch root with the pinned Lean binaries on PATH:

```sh
p=research/results
python research/order3_case35_rank2708_witnesses.py
python research/order3_case35_twenty_or_continuations.py --parent "$p/case35-first14-frontier-225.json" --representatives "$p/case35-first14-reps-225.json" --root 171 --count 8 --seconds 150 --verify "$p/case35-first14-r171-fourths-226.json"
python research/order3_case35_r171_certify.py | cmp - "$p/case35-first14-r171-proofs-226.jsonl"
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Rank2708WireLowerBound.lean research/statements/PlaneCase35Rank2708WireLowerBound.txt check
```

Lean 4.36.0, project checker verdict: **ACCEPTED (check)** for the stated witness lower bound. The kernel rechecked 2,147 constants, with only propext, Quot.sound and Classical.choice. All 94 definition-file hashes and the proof source matched the manifest. The eight regression tests passed. The fork's one-file comparison branch is `research/l-meta-2625-rank2708-wire-lower-bound`. The paused desk offered no standard assignment or reduction lease.
