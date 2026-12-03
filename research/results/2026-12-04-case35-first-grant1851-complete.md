# Case 35, first OR 1851

At 00:26 KST on 4 December 2026, the [project map](https://data.pequalnp.com/data/map/overview.7d80820de503.json) still marked L-meta-2625 conjectural. The desk returned `not_open / set_aside`. This session held no lease. The fork had 225 branch heads and seankim96 had no open upstream PRs. Both #7762 and #8170 were merged with an accepted intake check and no pending review requests. This session resumed from cumulative commit `cdea7d8d1490ab48b9c8f04f56bcf09a95e43553`.

## Completion of the numerical branch

The 17-gate prefix leaves 43 wires. Of the 46 suffix gates, the case budgets 17 guard-reading ANDs, 10 ordinary ANDs and 19 ORs with 19 guard reads overall. The relaxation allows free ANDs and sharing. On the 52 positive and 468 negative test rows, first representative 1851 is the OR of prefix wires 21 and 42. There are 27 negative rows with singleton cover number 18 even after that OR, excluding an AND-only completion. There are 2,905 maximal second choices, leaving 17 ORs.

* **2,896** choices fail the simultaneous cover bound on the tight rows. Two implementations compute the exact optimum. Each also has an independently validated 18-OR packing certificate on its 45-wire bank. Of these witnesses 2,786 use two pivots and 110 use three. The previous session's theorem applies. The audit checks the individual certificates in Python and can emit a Lean instance by rank.
* **5** additional choices equal previously excluded first representatives on all 520 tests. Original OR 1851 uses only prefix wires, so it can be computed second with the same cost. The exchanges (second to first) are 471 to 1301, 485 to 1594, 486 to 1595, 578 to 1255 and 586 to 1596.
* The remaining **4** choices fail projected continuation search on all positives and the 48 negatives with largest initial singleton cover, ties broken by index. Primary traversal, independent replay and an additional unfactorized replay produced the same frontiers.

| Second rank | Frontier sizes |
|---:|---|
|542|2603, 0|
|656|2353, 182, 0|
|658|204, 0|
|727|261, 0|

The exact cover DP used four workers, batches of twelve and no timeout. Primary search and replay had a depth cap of four and independent 20-second limits per rank after row selection. Five workers had 850 MiB each. The additional unfactorized pass had two workers, 850 MiB each and 45 seconds per rank. No pass timed out. A timeout is UNKNOWN. Initial cover maxima exceed the depth cap. The full numerical rerun reproduced the saved decisions. **EXCLUDED** applies to first choice 1851 in case 35. There are now 163 remaining first representatives, starting at 1861. Unrestricted 63-gate existence remains open.

## A coloring obstruction when a negative row permits one true OR

Let k be an OR budget. Take negative rows each admitting a packing of k positives. In such a packing every two distinct positives have their common input bits contained in the negative mask. Join two negative rows by an edge if they jointly admit a packing of k+2 positives, with at least one of the two negatives witnessing each pair.

If a native monotone circuit of fan-in at most two separates the inputs with at most k ORs, each selected negative requires at least k−1 ORs to be false on that row. Its signature therefore identifies either one true OR or none. These give at most k+1 colors. Two rows of the same color agree on every OR. Pulling the output back on these rows would cover their joint packing by at most k+1 conjunctions, which is impossible for an edge. Thus failure of (k+1)-colorability proves a lower bound of k+1 ORs. The Lean statement quantifies over arbitrary width, positive and negative masks, and color assignments. It allows any number of ANDs and wire sharing.

For the nine residual representatives at k=17, we enumerated 17-point singleton packings and tested pairs for 19-point packings. The clique-search cap was 20,000 nodes per query. All returned a decision. A greedy saturation-degree coloring was checked against every edge. In increasing rank order the graphs used 16, 11, 10, 10, 14, 12, 12, 12 and 14 colors. These are upper bounds on the chromatic numbers. None of these nine graphs yields an additional exclusion at budget 17. The ledger records vertices, edges, color assignments, search limits and the empty UNKNOWN lists.

## Reproduction

```sh
p=research/results/case35-grant1851-complete-175.json.gz
python research/order3_case35_grant1599_completion.py --checkpoint "$p" --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlanePivotColoringOrBound.lean research/statements/PlanePivotColoringOrBound.txt check
```

All three regression tests passed. The ledger retains both bank hashes, all second-rank outcomes and the remaining first-rank list.

The pinned Lean 4.36.0 repository checker returned **ACCEPTED (check)** against the coloring lemma's research statement, rechecking 2,187 constants with propext, Quot.sound and Classical.choice. All 94 definition hashes matched upstream `a5b4e61d6af16580d1f7fd10c06723884cca5346`. A separate concrete Lean application in `research/PlanePivotColoringExample.lean` proves at least three ORs on an eight-wire dual-rail problem. Each negative erases one pair of rails. At budget two the four negatives form a complete graph, whereas a circuit with two ORs could supply only three colors. The example file compiled with the pinned toolchain.

The desk had set the unit aside and the checker verdict concerns a sufficient lower-bound criterion. No upstream unit PR was opened. The [single-file proof comparison](https://github.com/open-goat/pequalnp-proofs/compare/a5b4e61d6af16580d1f7fd10c06723884cca5346...seankim96:research/l-meta-2625-pivot-coloring-or-bound) adds only the theorem file at commit `a1a9df03ff13deb9888ac40a649d7863b3f789e5`.
