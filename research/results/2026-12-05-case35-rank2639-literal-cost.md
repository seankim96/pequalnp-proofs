# L-meta-2625 · Case 35 after OR choices (14,162,2639)

Resume from `3c8fa2b5e03b48c3c4ace7ed0bd1db8b31c14ccc`. The [23:28 KST map](https://data.pequalnp.com/data/map/program/meta_complexity.08671f0bb5ed.json) on 5 December still marks the unrestricted 63-gate question as conjectural. The standard desk paused allocation and reported zero leases held. Upstream #7762 and #8170 were merged with accepted checks and no outstanding reviews. There were no open PRs from the account.

The search fixes Case 35's 17-gate prefix, 19 total guard reads, and a suffix with 20 OR, 17 guard-reading AND and nine ordinary AND gates. Zero-based OR choices 14, 162 and 2639 add wires 36 OR 37, 0 OR 2 and 13 OR 42. The finite problem uses the original 52 positive and 468 negative rows.

## Minimum literal cost

For flat monotone DNF on the resulting 46-wire bank, the objective is the sum of the lengths of the conjunctions. Each use of a wire costs one literal. There is no limit on the number of terms, and a repeated occurrence is counted again.

The lower certificate uses 44 positive anchors and negative indices 379, 263, 11, 167 and 153. A conjunction covering two different anchors would also cover at least one of those five negatives. Thus 44 different terms must be selected. Every bit present in any of the first 39 anchors is present in some listed negative. The term chosen for such an anchor therefore needs at least two literals. An empty term accepts every negative, so the five other selected terms need at least one literal each. Summing charges on distinct terms yields 39 × 2 + 5 = **83**. The Lean statement quantifies over every finite family of conjunctions and uses concrete masks. Its result applies independently of the search for the next OR.

The Python replay reconstructs those masks from the circuit, checks the literal lists in the Lean statement, and groups positive rows using compatibility of their bitwise intersections. Five groups have two rows, one group has four and 38 are singletons. For each it enumerates subsets of common bits in increasing order of width until a conjunction rejects every negative. The resulting 44-term DNF contains 39 binary terms and five singleton terms. Evaluating the witness on all 520 rows gives zero errors, so the 83-literal lower bound is sharp. The upper witness and the identification of the projected masks with the original rows are finite computations. For a binary, unfactored DNF tree with no sharing, a tree with 83 literal leaves has 82 internal gates. The witness realizes this with 39 ANDs and 43 ORs beyond the bank. Factoring a formula or sharing gates changes the cost model.

A separate finite audit minimized the number of negative witnesses for these same 44 anchors and 39 singleton exclusions. There are 31 maximal bit-mask obligations. The 468 negative rows give 98,869 distinct unions of two coverage signatures. Exhaustively testing whether any third negative covers all outstanding obligations gave zero successes. Rows 0, 138, 223 and 447 cover all 31 obligations, so four negatives are sufficient and necessary for this certificate. The Lean file uses the five negative rows above.

## Subtree exclusion

| Evasion query | Canonical candidates | Survivors | Variables | Clauses | Verdict |
|---|---:|---:|---:|---:|---|
| Third OR after (14,162) | 4,284 | 1, rank 2639 | 6,083 | 58,498 | UNSAT, LRAT verified |
| Fourth OR after (14,162,2639) | 4,364 | 0 | 5,791 | 57,998 | UNSAT, LRAT verified |

The third query tests evasion after excluding outputs dominated by the retained candidate. A separate fixed-survivor positive control was SAT, and its model satisfied every clause. Both LRAT certificates passed the pinned Lean Std checker. Repeating the certificate run reproduced the ledger byte for byte. Both canonical enumerations were also repeated. The budgets were 150 seconds per enumeration node, 10,000 nodes per clique search, 120 seconds per CaDiCaL query and 90 seconds per LRAT verification. None of these searches timed out. An exhausted time budget is UNKNOWN. The literal certificate needs no SAT solver.

Second choice 162 is closed under the fixed Case 35 constraints. Its closure removes three continuation paths including conditional transfers. There remain 229 second ranks, 2,114 paths, 849 representatives and 1,265 conditional transfers. The transfers were audited against all 520 rows. All eight Case 35 regression tests passed. Resume at the fourth OR after **(14,169,2578)**.

## Reproduce

With the pinned Lean 4.36.0 toolchain on PATH:

```sh
p=research/results
python research/order3_case35_rank2639_literals.py | cmp - "$p/case35-first14-r162-literals-224.json"
python research/order3_case35_first10_certify.py --first-rank 14 --second-rank 162 | cmp - "$p/case35-first14-r162-proofs-224.jsonl"
python research/order3_case35_continuation_frontier.py "$p/case35-first14-frontier-223.json" "$p/case35-first14-r162-fourths-224.json" "$p/case35-first14-reps-223.json" | cmp - "$p/case35-first14-frontier-224.json"
python research/order3_case35_third_representatives.py "$p/case35-first14-frontier-224.json" | cmp - "$p/case35-first14-reps-224.json"
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Rank2639LiteralCost.lean research/statements/PlaneCase35Rank2639LiteralCost.txt check
```

The initial draft reached Lean's elaboration heartbeat limit. Supplying the function and domain explicitly to the finite-sum identity resolved the timeout. The final file passed the repository checker. The checker scripts, verifier, definitions and toolchain configuration matched upstream `619577236504f6e36562159415a0c50336001f1e`. All manifest hashes were compared with their source files. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/619577236504f6e36562159415a0c50336001f1e...seankim96:research/l-meta-2625-rank2639-literal-cost) preserves the auxiliary proof on the fork.

```
manifest 1 94 7900a252a6d0b6555ccb19aa37ef9330ae8e2b0191cd9583f97fcb9b30fe250b
ACCEPTED (check): PEqualNP.Research.PlaneCase35Rank2639LiteralCost; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2148 constants
```
