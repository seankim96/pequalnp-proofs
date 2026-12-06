# L-meta-2625 · Case 35 · (14,461,2516)

Starting fork commit 038d87287d57a8a4d8fabe336eeb0bfb5307b44f. The December 6 05:18 UTC project export lists 2625 as a conjecture. New assignments were paused and the account held zero leases. PRs 7762 and 8170 were merged with accepted checker reports.

Fix the Case 35 17-gate prefix and 19 guard reads. The suffix inventory is 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. The screen grants free conjunctions between ORs. The first three ORs are (36,37), (22,42), (12,13). Of 4,196 fourth candidates, only rank 3539, OR(5,10), survived. The evasion CNF with that survivor blocked was UNSAT (5,578 variables, 57,245 clauses). Fixing 3539 in the parent control gave SAT and its model satisfied every clause. All 4,461 fifth candidates after 3539 were excluded. The evasion CNF was UNSAT (4,841 variables, 54,424 clauses). Both Lean Std LRAT checks passed. Both enumeration records and both certificate reports reproduced. Budgets: 150 seconds per enumeration node, 10,000 clique nodes per query, 120 seconds per CaDiCaL call and 90 seconds per LRAT check. Timeouts count as UNKNOWN. None occurred.

Including two previously certified substitutions (481,2517) and (774,2322), three paths disappear after rank 14. 1,927 paths remain, 786 of them representatives. Next representative: **(14,461,2527)**. The unrestricted 63-gate case remains open.

## Exact cost of a limit on the number of clauses reading AND(19,32)

For both the three-OR bank and the four-OR bank, append the same single AND. On the 52 positive and 468 negative samples, the minimum number of monotone CNF clauses subject to at most t clauses reading the appended wire is **max(185,221−t)** for every natural t (subtraction truncated at zero).

The general Lean theorem expands each marked clause C∨(a∧b) into the two clauses C∨a and C∨b, preserves its value on every row and gives the exact length m+u for m clauses of which u are marked. A 221-negative packing in the old bank therefore forces m+u≥221. A fresh 185-negative packing in the extended bank forces m≥185. For the upper bound we found 149 unmarked and 36 marked clauses in each extended bank by 0–1 set cover (HiGHS, 60-second limit per bank, optimal on both). The portable replay does not require HiGHS. It checks the packings, all 185 clauses and each of the 36 successive expansions against every sample. Thus each allowable number of uses from zero to 36 attains its lower bound. Above 36 the same 185 clauses suffice. This measures CNF clauses at fixed wires and does not settle the general circuit gate bound.

## Reproduction

With the pinned Lean 4.36.0 and CaDiCaL on PATH, from the archive root:

```sh
set -eo pipefail
p=research/results
python research/order3_case35_r461_clause_uses.py
python research/order3_case35_twenty_or_continuations.py --parent "$p/case35-first14-frontier-238.json" --representatives "$p/case35-first14-reps-238.json" --root 461 --count 1 --seconds 150 --verify "$p/case35-first14-r461-fourth-239.json"
python research/order3_case35_twenty_or_continuations.py --expand "$p/case35-first14-r461-fourth-239.json" --count 100 --seconds 150 --verify "$p/case35-first14-r461-fifth-239.json"
for level in fourth fifth; do
  python research/order3_case35_r171_certify.py "$p/case35-first14-r461-$level-239.json" | cmp - "$p/case35-first14-r461-$level-proofs-239.jsonl"
done
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneAndGrantClauseUses.lean research/statements/PlaneAndGrantClauseUses.txt check
```

All eight regression tests passed. The repository checker returned ACCEPTED (check) for the archived auxiliary statement under Lean 4.36.0. The kernel rechecked 2,149 constants with propext and Quot.sound. The manifest matched the submission and all 94 definitions files. The checker, verifier, definitions and toolchain pin match upstream 95e2b50cf50343c4baa27ce5e0b6958543efe7dc. The one-file fork branch is research/l-meta-2625-and-grant-clause-uses.
