# L-meta-2625 · Case 35 · OR ranks (14,377)

Parent b0c17d0423a217c6a4dbc0a6a62be106b83824f6. Fix the 17-gate prefix, 19 total guard reads, and a suffix with 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. Between OR grants the screen permits free conjunctions. On the canonical 52 positive and 468 negative rows, the first two OR grants are (36,37) and (8,16).

| Fixed ranks | Next OR choices | Survivors | Evasion CNF variables / clauses | Verdict |
|---|---:|---|---|---|
| 14,377 | 4,118 | 2511 = OR(13,42), 2848 = OR(21,42), 2868 = OR(13,21) | 5,219 / 54,620 | UNSAT with the three survivors blocked |
| 14,377,2511 | 4,196 | none | 4,854 / 53,763 | UNSAT |
| 14,377,2848 | 4,198 | none | 4,867 / 53,846 | UNSAT |
| 14,377,2868 | 4,371 | none | 4,819 / 53,405 | UNSAT |

Each fixed-survivor parent control returned SAT with a clause-checked model. The pinned Lean Std LRAT checker verified all four UNSAT certificates. All enumeration outputs and all four certificate records reproduced. The budgets were 150 seconds per enumeration node, 10,000 nodes per clique search, 120 seconds per SAT query and 90 seconds per LRAT check. Timeouts are UNKNOWN. No timeout occurred. The unrestricted 63-gate problem remains open.

The frontier removes three representatives and five known transfers. The latter paths after first rank 14 are (771,2092), (792,2092), (1534,2092), (1555,2092) and (1568,2153). For first rank 14, 214 second ranks and 1,933 paths remain, including 788 representatives and 1,145 conditional transfers. Next representative: **(14,459,2511)**.

## Which negative pairs cease to require distinct CNF clauses?

Fix a positive sample family and two negatives whose union contains some positive. A monotone clause accepting all positives cannot reject both negatives. Append a new wire equal to the AND of wires a and b. The Lean theorem characterizes exactly when the union of the two extended negatives ceases to contain any extended positive. The two negatives must have opposite operand patterns (10 and 01), and every previously covered positive must use both a and b. These two conditions together are sufficient.

Apply this criterion to the previous 221 negative indices, checking every pair still covers a positive on each of the three surviving banks. For each possible AND on a 46-wire bank, form a bipartite graph whose edges are precisely the pairs that lose their positive witness. A vertex cover deletes enough negatives to restore the packing. An equally large matching proves that no smaller deletion suffices. For every choice the replay verifies both certificates. Re-evaluating all extended row pairs directly also verifies the graph at each worst-case choice.

| Third grant | AND operand pairs including repeated operands | Choices retaining all 221 | Maximum necessary deletions | Unique maximizing AND |
|---|---:|---:|---:|---|
| 2511 | 1,081 | 989 | 39 | (19,32) |
| 2848 | 1,081 | 983 | 39 | (19,32) |
| 2868 | 1,081 | 983 | 39 | (19,32) |

Keeping only the old packing yields 182 retained indices at (19,32). Every other operand choice loses at most 31 of the original 221, so needs at least 190 clauses. For (19,32), the replay constructs a fresh packing of 185 negatives from all 468 rows and an explicit separating family of 185 clause masks. It verifies every pair in the packing, checks every clause on all 52 positives, and checks that every negative is rejected by some clause. Therefore, for each of the three banks, the minimum achievable clause count across all single-AND extensions is **exactly 185**, attained uniquely by (19,32) up to operand order. These are finite certificates checked by Python. The general pair criterion is checked separately in Lean.

## Reproduction

With the pinned Lean 4.36.0 binaries on PATH, run from the archive root:

```sh
p=research/results
python research/order3_case35_r377_and_damage.py
python research/order3_case35_twenty_or_continuations.py --parent "$p/case35-first14-frontier-236.json" --representatives "$p/case35-first14-reps-236.json" --root 377 --count 1000 --seconds 150 --verify "$p/case35-first14-r377-fourths-237.json"
for level in parent fourths; do
  python research/order3_case35_r171_certify.py "$p/case35-first14-r377-$level-237.json" | cmp - "$p/case35-first14-r377-$level-proofs-237.jsonl"
done
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneAndGrantLostPairs.lean research/statements/PlaneAndGrantLostPairs.txt check
```

Eight regression tests passed. The toolchain pin, checker and definitions tree matched upstream b28485bc40b0d974c2f8bac364ec5094fd9939f2. The 2026-12-06 03:24 UTC export listed 2625 as a conjecture. No lease was held while new assignments were paused. The one-file fork branch is research/l-meta-2625-and-grant-lost-pairs.

The repository checker returned ACCEPTED (check) for PlaneAndGrantLostPairs against its archived auxiliary statement. The kernel rechecked 2,147 constants and the manifest matched the submitted file and all 94 definitions files.
