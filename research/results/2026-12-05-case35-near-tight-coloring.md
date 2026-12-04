# L-meta-2625 — Near-tight pivot coloring and the rank-1577 frontier

Parent checkpoint `2a615a22a61749aaf1d8f9c2c68a0e74078d353d`. The project map at 2026-12-04 15:28 UTC classified the unrestricted 63-gate question as a conjecture. The desk did not issue this session a lease. Both existing PRs (#7762 and #8170) are merged.

## Graph obstruction for arbitrary widths and OR budgets

Choose negative pivots such that at each pivot there are k positive rows pairwise incompatible there. Two positives are incompatible at a pivot when their common input bits are all present at that pivot. Join two pivots by an edge if a packing of k+2 positives exists for the pair: each pair of these positives must be incompatible at one or both pivots. The particular packing may be different for every vertex and edge.

A monotone fan-in-two separator with at most k OR gates gives this graph a proper coloring with at most k+1 colors. The signature of a pivot lists all OR outputs there. Single-pivot capacity forces at least k−1 outputs to be false, so at most one output can be true. Color by its first true index, using the signature length if all outputs are false. If two pivots with an edge had equal colors, their equal-length signatures would agree. Joint capacity would then bound their packing by one plus the number of false outputs, at most k+1. This contradicts the edge's k+2 certificate. The checker statement quantifies over arbitrary input width, row lists, gate budget and circuit, with no AND count or fan-out constraint.

Thus a certified graph requiring more than k+1 colors excludes that bank and budget. This session proves the implication. The finite census below uses the existing cover tests, independently of the coloring theorem.

## Case 35 search

Keep the 17-gate prefix, 19 guard reads overall and a 46-gate suffix containing 20 ORs, 17 guard-read ANDs and nine ordinary ANDs. Fix its first OR to (28,34). After the second choice, conjunctions and sharing are free for the remaining OR-budget obstruction. All 52 positives and 468 negatives are used. The enumerator used four workers and a 90-second wall limit per node. An unfinished node retains verdict UNKNOWN.

| OR choice | Completed nodes | Canonical choices | Survivors |
| --- | ---: | ---: | ---: |
| Third | 12 | 50,185 | 62 |
| Fourth | 62 | 266,787 | 14 |
| Fifth | 14 | 62,722 | 0 |

The 12 second-OR roots beginning at 1577 closed by finite enumeration. At rank 1577 the only surviving third choice out of 4,302 was 2520; all 4,382 fourth choices failed. The reconstructed frontier has 143 second roots, starting at 1631. No search node timed out. All 12 third nodes were rerun, with additional replay samples at the fourth and fifth stages. All five case-35 regression tests passed.

At (1577,2520) the coloring probe used 5,000 search nodes per packing. Of 468 negatives, 41 reached the necessary single-pivot cover threshold of 17 and each supplied a packing of size 17. Testing all 820 pairs found 641 edges with a size-19 packing; the other 179 searches returned NO_PACK. All witnesses were checked pair by pair against the test matrix. The resulting graph admits the recorded 11-coloring, inside the allowed 18. Thus this graph criterion alone leaves the branch undecided. Its exclusion comes from the exhaustive fourth-OR pass. The packing search and its coloring were reproduced byte-for-byte.

Replay from the research repository root with Bash:

```sh
p=research/results
run=research/order3_case35_twenty_or_continuations.py
python "$run" --parent "$p/case35-twenty-or-frontier-199.json" --count 12 --verify "$p/case35-next-thirds-200.json"
python "$run" --expand "$p/case35-next-thirds-200.json" --count 99 --verify "$p/case35-next-fourths-200.json"
python "$run" --expand "$p/case35-next-fourths-200.json" --count 999 --verify "$p/case35-next-fifths-200.json"
python research/order3_case35_continuation_frontier.py "$p/case35-twenty-or-frontier-199.json" "$p"/case35-next-{thirds,fourths,fifths}-200.json | cmp - "$p/case35-twenty-or-frontier-200.json"
python research/order3_case35_rank1577_coloring.py | cmp - "$p/case35-rank1577-coloring-200.json"
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneNearTightPivotColoring.lean research/statements/PlaneNearTightPivotColoring.txt check
```

The pinned Lean 4.36.0 repository checker returned ACCEPTED (check) for PlaneNearTightPivotColoring, rechecking 2,191 constants. Its manifest matched the checked source and 94 upstream definition modules at `044e3e371e3a91097fad7bf00e76e8aba2aa7c21`. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/044e3e371e3a91097fad7bf00e76e8aba2aa7c21...seankim96:research/l-meta-2625-near-tight-pivot-coloring). This supporting theorem has its own statement and the unrestricted assignment remains unresolved.
