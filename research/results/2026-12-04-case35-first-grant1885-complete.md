# L-meta-2625 · Case 35 · First OR 1885

The project snapshot generated at 11:21 KST on 4 December 2026 lists L-meta-2625 as a conjecture. The exact-unit desk request returned a null gap (“not open”). Three reductions are live. This run held no lease. The starting fork commit was `8fe9a83cfcd06515d4038aeeb019b00431e295d1`. We checked the 237 advertised fork heads and the author's upstream PRs. Both #7762 and #8170 were merged with accepted checks and no requested changes. No upstream PR by seankim96 was open.

## Numerical branch exclusion

The fixed 17-gate prefix exposes 43 wires. The 46-gate suffix has 19 ORs, 17 guard-reading ANDs, 10 other ANDs and 19 guard reads. The search relaxation allows free conjunctions and sharing. All truth words use the checkpoint's 52 positives and 468 negatives.

First OR 1885 is `w14 OR (w12 AND w16)`. Before a second OR, negative rows 46, 377 and 379 each need 19 pivot-false terms to cover the positives. A conjunction-only finish is impossible. A second OR leaves 17 ORs available. A negative row needing exactly 18 terms forces all 17 remaining ORs false on that row. Such rows jointly permit at most 18 clean conjunctions covering the positives.

| Treatment of the maximal second choices | Count |
| --- | ---: |
| Joint cover needs 25–45 terms, exceeding 18 | 2,904 |
| Exchange with an excluded first grant | 1 |
| Outstanding second choices | 0 |

The ledger holds one packing certificate for each of the 2,904 direct exclusions. A collection of 36 reusable certificates also covers these choices. Second rank 410 has the same 520-bit word as first grant 1584, previously excluded. Grant 1885 uses only original bank wires and free conjunction, so it remains available after the exchanged grant. No search timeout contributed an exclusion. There are now 151 remaining first ranks, starting at 1887. The unrestricted 63-gate question remains open.

## Exact cost of an arbitrary auxiliary bank on a single negative

The theorem `PlaneMultipleAuxiliaryCover` characterizes monotone fan-in-two circuits using at most k ORs, with unbounded ANDs, on nonempty positive rows and one negative n. From the base and auxiliary banks choose two finite sets of columns, all false on n. Charge each distinct column once. Treat an auxiliary column also available in the base as a base column. A separating circuit exists exactly when one can choose at most k+1 columns in total, with the selected base columns covering every positive missed by the selected auxiliaries. The forward implication extracts a cover from a native circuit, removes repeats and partitions it by base membership. The reverse implication constructs a binary OR circuit. The result allows repeated columns, unused auxiliaries, zero ORs and an empty residual set.

For each negative and second choice, the code compares the minimum term count over neither grant or either grant singly with the optimum when both are available. Each candidate subset pays for the pivot-false grants it selects and solves the remaining cover problem on the 43 original wires. This is a projection onto one negative with all 52 positives.

| Effect of allowing both grants | Negative/second-rank pairs |
| --- | ---: |
| Same optimum | 1,347,997 |
| Minimum decreases by one term | 11,543 |

At negative 4 and second rank 217, the optimum falls from 16 to 15 terms. In 27 entries across 25 distinct second ranks the gain crosses from more than 18 to at most 18 terms. A search that tests the two helpers only separately could falsely exclude these entries. Passing one negative alone does not establish feasibility on the other 467. The ledger records the SHA-256 of all 1,359,540 pairs of term counts in negative-major then rank order, each entry encoded as two unsigned bytes.

## Reproduction and solver budget

Run from the research root. The official checker invocation below uses the repository's pinned Lean 4.36.0.

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1885-complete-187.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneMultipleAuxiliaryCover.lean research/statements/PlaneMultipleAuxiliaryCover.txt check
```

Residual covers used four workers in batches of 12 without a timeout. Packing search allowed 20,000 nodes per query. The two-grant calculation had no deadline. Its replay uses a direct solver on the extended bank for each distinct eligible second support on each pivot. Depth-four projected search (20 seconds per traversal) and raw replay (120 seconds per job) had zero jobs. Timeout would be UNKNOWN.

Pinned Lean and the repository checker returned **ACCEPTED (check)** for the auxiliary-bank theorem. The kernel re-checked 2,207 constants. The manifest listed one research module and 94 definition modules, whose hashes were checked against upstream `63dce50e44a50992d7ef32b66139bebc2e87da0c`. All three case-35 regression tests passed. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/63dce50e44a50992d7ef32b66139bebc2e87da0c...seankim96:research/l-meta-2625-multiple-auxiliary-cover) contains the verified file at `302d170c00228e5becdac2666ade1a514d80aca7`. The comparison is ready for inspection. The project requires an exact desk unit or an eligible reduction for an upstream PR.
