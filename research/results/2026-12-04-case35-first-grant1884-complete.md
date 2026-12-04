# L-meta-2625 · Case 35 · First OR 1884

The [project assignment](https://data.pequalnp.com/data/lemma/L-meta-2625.20e5c8a55a15.json) remained a conjecture in the 10:37 KST snapshot of 4 December 2026. The desk listed three live reductions and returned a null gap (“not open”) when asked for the exact unit. No lease was acquired. The fork had 236 branch heads; seankim96 had no open upstream PRs. PRs #7762 and #8170 were merged with accepted checks and no actionable comments. This session continued from `decead5a7a0b2ad1c82c5a8b41db1cbfd0ccf9f3`.

## Case and verdict

The 17-gate prefix exposes 43 wires. The 46-gate suffix has 19 ORs, 17 guard-reading ANDs, 10 ordinary ANDs, and 19 total guard reads. The relaxation grants free conjunctions and sharing. On the 52 positive and 468 negative tests the first OR ranked 1884 equals `w14 OR (w6 AND w16)`. After it, at least 19 pivot-false terms are needed to cover the positives for each of negative rows 46, 198 and 200. In particular, a continuation using only conjunctions cannot finish.

Charging a second OR leaves 17 ORs. Among 2,977 maximal second choices, 2,976 fail the joint test on their tight negative rows: the clean conjunction-cover minima are between 27 and 45, above the allowance of 18. Packing certificates were found for each, with 33 reusable certificates covering these choices. The remaining rank, 415, has the same 520-bit truth word as previously excluded first grant 1584. The prefix already supplies both operands of OR 1884, so the two grants can be exchanged.

**Numerical verdict:** first OR 1884 excluded in case 35. The ledger leaves 152 first representatives starting with 1885. Unrestricted 63-gate existence remains open.

## An exact recurrence for one auxiliary wire

The Lean theorem `PlaneAuxiliaryCoverRecurrence` allows arbitrary input columns, nonempty positive rows, a single negative n, any auxiliary Boolean column w and any OR budget k. After appending w, a native monotone fan-in-two circuit separating the labeled rows within k ORs exists if and only if at least one of the following holds:

* At most k+1 original columns, each false at n, cover every positive.
* w is false at n and at most k original columns, each false at n, cover every positive missed by w.

The forward proof extracts a cover from a native circuit and deletes the occurrences of w if it was selected. The reverse proof compiles the selected columns into a binary OR circuit. The statement permits repeated or redundant columns and covers k=0 and an empty residual set. The unrestricted number of ANDs in this projection is part of the theorem.

## Six negative rows suffice for all the direct numerical exclusions

Applying the recurrence to every maximal second choice and every single negative gives a 468 by 2,977 matrix of 1,393,236 exact projected OR counts. All 52 positives are required in every entry. Rows 46, 198 and 200 individually rule out 2,567, 2,592 and 2,566 ranks respectively. The union has size 2,770, and rows 46 and 200 already suffice for that union. Every one of these 2,770 ranks has worst single-negative optimum 18. The other 207 have worst single-negative optimum 17.

A greedy search selected rows **46, 104, 200, 263, 270, 402**. For each rank we recomputed cover costs on the six rows. If an individual row needs 19 or more terms, 17 ORs cannot suffice. Otherwise all the rows needing exactly 18 terms must have every remaining OR false under a putative 17-OR separator. Their joint clean-cover size must then be at most 18. Recomputing this joint cover independently yields:

| Result on the six selected negatives | Second choices |
|---|---:|
| Excluded on a single negative | 2,770 |
| Excluded only after applying the joint test | 206 |
| Left by both tests | 1 (rank 415) |

Six is a sufficient row count. No minimality claim is made for the joint screen. The separate exchange for 415 uses the complete 520-bit truth word. The six-row computation audits the ranks of this fixed first branch; the general Lean theorem verifies the recurrence underlying the singleton calculations.

## Reproduction

Run from the research root:

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1884-complete-186.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneAuxiliaryCoverRecurrence.lean research/statements/PlaneAuxiliaryCoverRecurrence.txt check
```

The residual DP used four workers, batches of twelve and no timeout. Packing queries allowed 20,000 search nodes each. The one-negative matrix and six-row DP used no deadline. The matrix hash covers the OR optima as unsigned bytes in negative-major, then rank order. Replay checks the recurrence against an extended-bank solver for each distinct eligible support on each pivot. No depth-four or raw projected search job was required. No solver returned UNKNOWN.

The repository checker returned **ACCEPTED (check)** for the general recurrence under pinned Lean 4.36.0. The kernel re-checked 2,208 constants. The manifest listed one research module and 94 definitions with hashes matching upstream `e997421e2f20f31055512b25375719dc938ebf69`. All three case-35 regression tests passed. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/e997421e2f20f31055512b25375719dc938ebf69...seankim96:research/l-meta-2625-auxiliary-cover-recurrence) contains the checked theorem. Its conclusion is a projected feasibility equivalence. The desk already has three live reductions; no upstream PR was opened for this lemma.
