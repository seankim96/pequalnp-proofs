# L-meta-2625 — Case 35, OR ranks (14,376)

Parent checkpoint 3886111551f9ed23e58b1c0b424ca6a8d78a9072. Fix the 17-gate prefix, 19 total guard reads, and a suffix containing 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. The canonical screen grants free conjunctions between OR choices and evaluates the 52 positive and 468 negative rows. The first two ORs join (36,37) and (2,16).

| Fixed ranks | Next OR choices | Survivors | Evasion CNF | Result |
|---|---:|---|---|---|
| 14,376 | 4,197 | 2572 = OR(13,42) | 6,174 variables, 58,932 clauses | UNSAT with 2572 blocked |
| 14,376,2572 | 4,276 | none | 5,944 variables, 58,765 clauses | UNSAT with no blocks |

The parent fixed-grant control was SAT and satisfied every clause. Both enumerations reproduced. Both CaDiCaL UNSAT results were verified using Lean Std LRAT, and both certificate records reproduced byte for byte. Limits: 150 seconds per enumeration node, 10,000 nodes per clique search, 120 seconds per SAT query and 90 seconds per LRAT replay. No timeout occurred. A timed-out query is UNKNOWN.

The previous transfer certificates also close (14,771,2091) and (14,792,2091). For first rank 14, there are 215 second ranks and 1,941 open paths: 791 representatives and 1,150 conditional transfers. Next representative: **(14,377,2511)**.

## Why counting clauses alone cannot distinguish pure OR extensions

For width n and any m, the Lean theorem translates an m-clause monotone CNF in either direction between the original input bank and a bank extended by any finite sequence of binary ORs. It preserves the function on every input of width n, including out-of-range reads and repeated literals. To remove a grant, replace its address in each clause by its two operands. To add it, retain valid input addresses and shift out-of-range addresses past the new wire. Applying the translations in sequence preserves the number of clauses. Clause widths can change.

For the present bank, the independent replay constructs 221 negative test rows such that the bitwise union of every pair contains a positive row. A clause which accepts all positives cannot reject both members of such a pair. Hence at least 221 clauses are necessary. The recorded 221 explicit clause masks accept all positives and jointly reject every negative. The replay checks all 24,310 pair witnesses, both ends of the bound, and all clause evaluations after inlining the three ORs. This is an exact finite CNF clause-count result. The numerical certificates were checked by the replay script. The separate Lean theorem concerns the general invariance under OR extensions. The unrestricted 63-gate question is still open.

## Reproduction

Put Lean 4.36.0 from the repository pin on PATH and run from the archive root.

```sh
p=research/results
python research/order3_case35_r376_clause_count.py
python research/order3_case35_twenty_or_continuations.py --parent "$p/case35-first14-frontier-235.json" --representatives "$p/case35-first14-reps-235.json" --root 376 --count 1000 --seconds 150 --verify "$p/case35-first14-r376-fourths-236.json"
for level in parent fourths; do
  python research/order3_case35_r171_certify.py "$p/case35-first14-r376-$level-236.json" | cmp - "$p/case35-first14-r376-$level-proofs-236.jsonl"
done
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneOrGrantsPreserveClauseCount.lean research/statements/PlaneOrGrantsPreserveClauseCount.txt check
```

Eight regression tests passed. The toolchain pin, checker and definitions tree matched upstream e954b48f1b866df466d64b6c400ab158a33236d9. The 2026-12-06 02:23 UTC export lists unit 2625 as a conjecture. The desk was paused with zero leases held. The one-file fork branch is research/l-meta-2625-or-grants-preserve-clause-count.

The repository checker returned ACCEPTED (check) for PlaneOrGrantsPreserveClauseCount against its archived auxiliary statement. The kernel rechecked 2,160 constants, and the manifest matched the submitted file and all 94 definitions files.
