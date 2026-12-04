# L-meta-2625 · Case 35 · Two-grant continuation replay

Research parent `9aa2f3f7188a3dea286fe9edee0d3c2c356338bc` left 46 distinct continuations (92 ordered pairs, 27 first ranks). This run computationally excludes **46/46**, leaving **0 distinct continuations, 0 ordered pairs and 0 first ranks**. Together with the earlier numerical exclusions, this exhausts all 2,905 maximal first grants. Even allowing free conjunctions and arbitrary sharing, a suffix separating these 520 rows after this fixed prefix needs at least 20 OR gates. This is a computational lower bound for the fixed prefix. Other prefixes and suffix gate allocations remain possible. The unrestricted 63-gate existence question remains open.

## Scope and checks

Fix case 35's 17 gates through AND(7,41). At exactly 19 physical reads of the guard by AND gates, the 46-gate suffix allocation under study has 17 guard-reading ANDs, ten ordinary ANDs and 19 ORs. The search allows unlimited ANDs and reuse between ORs. Its full specification uses 52 positive and 468 negative tests. With the two OR grants paid, a continuation has at most 17 ORs. For each ordered input bank the replay uses all positives and the 48 negatives with the largest single-pivot costs, breaking ties by row index. Failure already on this projection excludes the complete bank.

Shared jobs use equality of the two 520-bit truth columns in reciprocal order. At each of at most four additional OR levels, the search retains the maximal admissible banks. An empty frontier is decisive when the initial pivot-cover bound forces the search to reach that level. For (1911,510) and its reciprocal (1992,464) the initial maximum cover was 17 and the successive frontiers contained 2,186, 2,115 and zero banks. The primary screen, factored replay and raw enumeration all returned these counts.

The previous timeouts remain in the parent ledger. Each of the 46 fresh jobs received 45 seconds for the primary search, 45 seconds for the factored replay and up to 120 seconds for raw replay, with four workers capped at 850 MiB per process. Only matching empty-frontier runs across all three calculations count as exclusions. The first pass confirmed 45 of 46. The remaining factored replay timed out and was recorded as UNKNOWN. A separate run of (2359,550), reciprocal (2422,545), used 180 seconds per factored traversal and 300 seconds for raw replay. All three traversals returned 2,372, 6,899, 6,684, then zero, resolving the last case. Exact row lists, per-level counts, reciprocal orientations and remaining cases are in the [retry ledger](case35-two-grant-retries-196.json.gz).

Fresh replay reproduced the 45 initial exclusions and the separately budgeted last exclusion, including each raw frontier. All five case-35 regression tests passed.

The audit regenerated all 12,052 original conjunction columns, the 92 canonical terms and their 3,954 pairwise unions. Of these, 108 were already covered by the closed grant in [checkpoint 160](2026-12-03-case35-delayed-or-cover.md). The maximal representatives of the other 3,846 unions reproduced the archived list of 2,905. The audit verified the hashes and nesting of the 34 prior checkpoint links from the parent back to checkpoint 161. Historical solver executions are inherited; the new exclusions are replayed separately.

## Lean result

The one-file theorem `PlaneGrantInputReindex` takes any map on the primary coordinates of a fixed-width input and rewires the given monotone fan-in-two circuit. The new circuit retains the gate count and the complete ordered list of gate operations. If its input values agree with the original values along the map, its output equals the original output. This includes swapping the last two input coordinates of a 45-wire continuation bank. It also allows repeated coordinates. The induction renames primary reads and the output, fixes generated-wire indices, and preserves the evaluator's false default for out-of-range reads.

Pinned Lean 4.36.0 and the repository checker returned **ACCEPTED (check)**. The kernel re-checked 2,164 constants; the source hashes matched the contribution and 94 upstream definition modules at `c04ffc77d3a0fef32c45e0d96f58fdc1fb12a184`. This verdict covers the reindexing theorem. The finite search figures above come from the numerical replay. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/c04ffc77d3a0fef32c45e0d96f58fdc1fb12a184...seankim96:research/l-meta-2625-grant-input-reindex), fork commit `245351a3c46c8eeebbf9cc6393f71f5f8660f0f4`.

```sh
python research/order3_case35_projection_retries.py research/results/case35-two-grant-retries-196.json.gz --replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrantInputReindex.lean research/statements/PlaneGrantInputReindex.txt check
```

## Starting the 20-OR allocation

Keep the prefix and nineteen guard reads, but allow twenty suffix ORs and nine ordinary ANDs. The [existing two-gate result](2026-11-28-case35-h19-first-two-gates.md) forces the first two non-guard gates to be ORs. Fix the first one to OR(28,34). Before the second OR, freely allowing a guard mask on each available wire gives 74 distinct columns and 2,515 distinct pairwise unions. This over-approximates the physical choices.

If the two granted columns can both be dominated by conjunctions from the original bank plus a single realizable OR grant, a successful circuit could replace its first two ORs with just one. The 18 remaining ORs would yield a separator with at most 19, contradicting the closed numerical search. Dominance means at least the original values on positives and at most the original values on negatives; AND and OR preserve these inequalities row by row.

Among 3,954 realizable single-OR donors, nine can supply the fixed first grant this way. Of the 2,515 possible second columns, 1,336 can already be supplied with the first grant itself. Trying all nine donors excludes ten additional columns, giving **1,346 excluded and 1,169 unclassified**. The full scan and independent witness reevaluation used exact bit operations on all 520 tests and no time limit. The [20-OR ledger](case35-twenty-or-28-34-196.json.gz) retains a donor for each exclusion, the hash of the sorted second columns and all remaining indices. Reproduce with:

```sh
python research/order3_case35_twenty_or_compression.py --verify research/results/case35-twenty-or-28-34-196.json.gz
```

Resume at second-column index 3 in the new ledger's sorted order. The 19-OR archive is exhausted.

On December 4 the desk retained the conjecture with three live reductions and returned no exact-unit lease. No lease was renewed or released. At the start of this run the fork had 246 branch heads and the account had no open upstream PRs. PRs [7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) are merged and have accepted checks and no outstanding requests. The lemma does not conclude the posted unrestricted existence statement; it was preserved on the fork.
