# Case 35 · L-meta-2625 · ranks (14,372)

Starting from cbb419515945e999e1f4f78dc13f7ee31c247b7f, fix the 17-gate prefix, 19 total guard reads and a suffix containing 20 ORs, 17 guard-reading ANDs and 9 ordinary ANDs. The relaxed screen grants free conjunctions between OR grants. The first two grants join wires (36,37) and (0,16), respectively. Rows are the canonical 52 positives and 468 negatives.

| Fixed OR ranks | Candidate next grants | Survivors | Evasion CNF | Verdict |
|---|---:|---|---|---|
| 14,372 | 4,114 | 2507 = OR(13,42) | 6,399 variables, 59,971 clauses | UNSAT with 2507 blocked |
| 14,372,2507 | 4,192 | none | 5,751 variables, 57,857 clauses | UNSAT with no blocks |

The parent fixed-grant control was SAT and its model satisfied every clause. Both complete enumerations reproduced. CaDiCaL generated both UNSAT certificates and Lean Std verified the LRAT proofs. The certificate records also reproduced byte for byte. Budgets were 150 seconds per enumeration node, 10,000 nodes per clique search, 120 seconds per SAT query and 90 seconds per LRAT check. Timeouts count as UNKNOWN. Neither query timed out.

## Exact effect of the surviving grant

At negative pivot 48, consider a single disjunction of bank wires that accepts all 52 positive flags and rejects the pivot. A wire can contribute only if it is false at that pivot. Before the grant there are 19 flags whose sets of available contributing wires are pairwise disjoint. Each needs a different literal, and an explicit choice of 19 wires suffices. After the grant there are 18 such disjoint flags, and an explicit 18-wire clause suffices. Thus every minimum-width clause after the grant uses wire 45. The Lean theorem certifies the two exact optima and allows repeated literals. Independent enumeration counts eight minimum clauses before the grant and four after, counting distinct sets of literals. The width measures one separating clause. Gate counts for the unrestricted circuit remain open.

Updating the frontier removes one representative and two paths covered by previously checked transfers. Under first rank 14 there are 216 second ranks and 1,944 paths left: 792 representatives and 1,152 conditional transfers. Next representative: (14,376,2572).

## Reproduction

Use the pinned Lean 4.36.0 binaries on PATH from the archive root.

```sh
p=research/results
python research/order3_case35_r372_essential_grant.py
python research/order3_case35_twenty_or_continuations.py --parent "$p/case35-first14-frontier-234.json" --representatives "$p/case35-first14-reps-234.json" --root 372 --count 1000 --seconds 150 --verify "$p/case35-first14-r372-fourths-235.json"
for level in parent fourths; do
  python research/order3_case35_r171_certify.py "$p/case35-first14-r372-$level-235.json" | cmp - "$p/case35-first14-r372-$level-proofs-235.jsonl"
done
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35R372EssentialGrant.lean research/statements/PlaneCase35R372EssentialGrant.txt check
```

All eight regression tests passed. Upstream fef20eb20c391a59a33a597bfb149f51f6519494 has the same checker, Lean toolchain pin and definitions tree. The desk was paused, with no lease held, and the live export listed 2625 as a conjecture. The auxiliary one-file fork branch is research/l-meta-2625-r372-essential-grant.

The project checker returned ACCEPTED (check) against the recorded auxiliary statement, rechecking 2,149 constants. The manifest matched the submitted file and all 94 definitions files. The two transferred paths removed are (14,771,2090) and (14,792,2090).
