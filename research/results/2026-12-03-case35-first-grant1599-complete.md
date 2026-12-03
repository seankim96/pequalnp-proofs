# Case 35, first OR representative 1599

Assignment L-meta-2625 remained conjectural in the [12:23 UTC project map](https://data.pequalnp.com/data/map/overview.f60a37171d5a.json). The desk returned `not_open / set_aside`. No lease was obtained, renewed or released. Both #7762 and #8170 had merged with accepted intake and no outstanding change requests. There were no open upstream PRs by seankim96. The fork had 222 branch heads when checked. This session resumed at cumulative commit `344998849518659ebb3d55d35f32e99938afc11a`.

## Numerical exclusion

Case 35 fixes a 17-gate prefix and 19 total guard reads. Its 46 remaining gates have budgets of 17 guard-reading ANDs, 10 other ANDs and 19 ORs. The numerical model relaxes the AND budget and allows wire sharing. On the 52 positive and 468 negative tests, first representative 1599 equals prefix wire 13 OR prefix wire 22. Each OR combines at most two free conjunctions. Signed dominance leaves 3,047 maximal second ORs. Before the second OR, 27 negative rows have individual cover number 18, so an AND-only completion is impossible. After it the budget is 17 ORs.

* **3,038** second choices fail the exact simultaneous cover test. For each choice, retain all previously tight negative rows whose individual cover number is still 18. All 17 available ORs must reject each such row. Pulling the output back through the OR gates therefore gives a cover of the positives by at most 18 input conjunctions rejecting these rows together. Two exact cover calculations (canonical terms and direct input masks) gave the same minimum, strictly greater than 18 for the excluded ranks. Four workers, batches of twelve, no timeout.
* **3** additional choices equal earlier excluded first representatives on all 520 tests. The respective second-to-first rank exchanges are 466 to 1530, 509 to 1815 and 615 to 1803. Original OR 1599 uses only prefix wires and can be built immediately after the donor in one OR. The two presentations differ only by the order of the two grants.
* **6** remaining choices fail on all 52 positives and a projection to the 48 tightest negatives (ties by index). Depth cap 4, five workers, 850 MiB address-space cap per worker, 20 seconds separately for each primary and replay traversal. Traversals agreed on the frontier sizes below. Each initial maximum was at least 17, covering also continuations shorter than the depth cap.

| Second rank | Frontier sizes in both traversals |
|---:|---|
|458|201, 181, 0|
|469|2668, 0|
|475|2757, 0|
|672|200, 0|
|678|2620, 182, 0|
|779|262, 0|

Numerical verdict for first representative 1599 is **EXCLUDED**. No deciding pass timed out. Timeouts are UNKNOWN. Of 2,905 original first representatives, 166 remain in this case. The next is 1796. The unrestricted 63-gate question remains open.

## An 18-OR lower bound with arbitrary auxiliary inputs

The native Lean circuit receives the 43 prefix wires and any finite list of auxiliary Boolean input functions. Every auxiliary input must be true at each of two fixed negative rows, indices 310 and 316. Their values are unconstrained on positive rows. Any fan-in-at-most-two monotone circuit that accepts all 52 positives and rejects both negatives needs at least 18 OR gates, allowing arbitrary ANDs and sharing.

Each pivot admits a packing of 18 positives. A conjunction that rejects that pivot can cover at most one packed positive. With at most 17 ORs, every OR must consequently be false on both pivots. Pullback then gives at most 18 initial conjunctions rejecting both, whereas a joint packing has 19 positives. Monotonicity allows auxiliary wires to be replaced by true everywhere: positive outputs stay true and both negative inputs are unchanged. The unrestricted number of auxiliaries is why the same obstruction applies to many possible grants.

The fork audit reconstructs all 52 positive and both negative 43-bit masks and all three Lean packing literals directly from the prefix bank. It checks their pairwise incompatibilities. First OR 1599 and **809** of its 3,047 maximal second ORs are true on both pivots, so the lemma directly precludes a 17-OR continuation for those representatives. This count overlaps the numerical exclusions. The bridge from ranked model words to the Lean literals is checked by Python. The Lean theorem itself quantifies over native circuits on the displayed masks. For certificate discovery we searched for 18-cliques at individual pivots and 20-cliques at pairs, with 20,000 search nodes per graph; only the displayed witnesses are required to verify the theorem.

## Reproduction and checkpoint

From the cumulative branch root:

```sh
OPENBLAS_NUM_THREADS=1 python research/order3_case35_grant1599_completion.py --recompute
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1599CommonTrue.lean research/statements/PlaneGrant1599CommonTrue.txt check
```

The gzip ledger contains the ordered second-bank digest, the previous checkpoint digest, all 3,047 rank records, the six row projections and both traversal histories, the exchanges, packing witnesses, search budgets and the 166 remaining first ranks. The full numerical rerun reproduced the ledger. All three regression tests passed.

The checker returned **ACCEPTED (check)** against the research statement fixture on pinned Lean 4.36.0. The kernel rechecked 2,205 constants with propext, Quot.sound and Classical.choice. The manifest matched all 94 upstream definition sources at `a80c1848fd6b0badead8e0c05292dd2b7966030c` and the published proof file. The checked one-file branch is commit `102cbab0aa7425bebd70d3dd08e46fc4e532a0cf`. The desk has set the assignment aside and this auxiliary theorem covers a restricted model, so no upstream unit PR was opened. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/a80c1848fd6b0badead8e0c05292dd2b7966030c...seankim96:research/l-meta-2625-grant1599-common-true).
