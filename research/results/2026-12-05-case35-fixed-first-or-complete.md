# L-meta-2625 — Four negative pivots constrain the third OR at rank 2011

The session resumes at `ee2bbe25c8d89262b214a771c2828b9adf95e2de`. The project map generated on 2026-12-04 at 18:26 UTC marked L-meta-2625 as a conjecture. The desk returned no lease for this unit. The author's two requested PRs (#7762 and #8170) had been merged and had no outstanding reviews. There were no open upstream PRs by this author.

## The restricted circuit lower bound

Use the Case 35 17-gate prefix with 19 guard reads overall and a suffix allocation of 20 ORs, 17 guard-reading ANDs and nine other ANDs. The first suffix OR is (28,34). The second OR at rank 2011 is (5,42). The search after the second OR allows arbitrary conjunctions and unrestricted sharing. A third OR would leave 17 OR gates available.

Number the 468 negative rows from zero. Consider four of them: 46, 197, 263 and 273. Give the suffix the 45 prepared input wires and an extra Boolean wire of arbitrary value on each row. If that wire is true on any two of the four pivots, separating even those two negatives from the 52 positives requires **at least 18 further ORs**. This excludes a family of third ORs without fixing their operands or their values on any positive input.

Each pivot admits a packing of 18 positives. At most 17 ORs would force every OR in the suffix to be false at that pivot. For each of the six possible pairs there is a joint packing of 19 positives. At identical all-false signatures its capacity would be at most 18. Setting the extra input to true at all positives only enlarges the output of a monotone circuit, and preserves both selected negative evaluations. The ten explicit packings are in the Lean file. The finite packing search used a 5,000-node budget per clique call, and found every requested witness. The replay independently checks all pairs of each returned packing against the individual input columns.

## Counting third ORs

Of 4,371 distinct canonical third-OR truth columns, 442 hit exactly two of the four pivots, 460 hit three, and 541 hit all four. The bound therefore rules out 1,443 choices. The independent joint-cover census also excludes these 1,443. The exclusions overlap. Before canonicalization there are 12,164 distinct nonempty conjunction truth columns. Of their 73,987,530 unordered operand pairs with repetition, 2,356,449 satisfy the same condition. Different operand pairs can produce the same truth column. A direct traversal of all operand pairs reproduced that count.

The explicit project prefix was evaluated on all 520 raw test rows and matched the transposed bank. The replay also compares the actual Lean positive and negative constants to those computed from the bank. The statement uses prepared inputs with the high bit used to label their true-wire encoding. The suffix input supplied to the circuit replaces this last bit with the arbitrary grant. The link between the rank enumeration, raw project rows and these masks is checked computationally.

The repository checker returned **ACCEPTED (check)** for `PlaneCase35Rank2011PivotHits` with Lean 4.36.0. The kernel rechecked 2,223 constants; the manifest matched the submitted source and all 94 definition modules at upstream `244bf514bb8e4600b3d92653c067845a7254d8bc`. An earlier version also encoding the entire raw-prefix image compiled, but its verifier terminated with exit 137 and gave no verdict. The accepted version states the result directly on the prepared masks. The one-file branch was fetched back from GitHub and compared byte for byte. The theorem is supporting work and the desk did not grant a reduction for this unit. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/244bf514bb8e4600b3d92653c067845a7254d8bc...seankim96:research/l-meta-2625-rank2011-pivot-hits).

## Closing the fixed first-OR branch

All 91 outstanding second ranks were excluded by exhaustive continuations. Across the chain of checkpoints, this leaves zero of the 2,515 possible second ranks under first OR (28,34). The first OR is rank 556 in the sorted physical first-grant envelope (zero based). The conclusion is a computational exclusion for this prefix, allocation and first OR. Only the rank-2011 pivot-hit theorem received a Lean checker verdict.

| Next OR | Distinct nodes completed, including retries | Candidate choices at those nodes | Survivors |
| --- | ---: | ---: | ---: |
| Third | 91 | 383,312 | 536 |
| Fourth | 536 | 2,359,161 | 150 |
| Fifth | 150 | 684,380 | 0 |

The initial fourth pass had 510 complete jobs and 26 UNKNOWN at a 90-second wall limit. Two root-2011 jobs finished on sequential 90-second retries. The other 24 finished with a 240-second per-node budget, three workers. Every other stage used a 90-second per-node cap and four workers per batch. Digests for all of the initial timeouts are omitted, and those paths stayed in the frontier until a separate complete retry was available. No unresolved timeout remains. The 3,426,853 examined choices count tree edges at completed nodes, not distinct unrestricted circuits. Rank 2011 had 32 surviving third choices, four surviving fourth choices, and no surviving fifth choice.

Rebuilding the final frontier from the parent and ordered ledgers yielded an identical byte stream. All 36 recorded input digest references across frontiers 197 through 203 matched. All five Case 35 regression tests passed. An initial parallel third-level sample replay did not reproduce the ledger at its original wall budget. A subsequent sequential replay with a 240-second per-node cap reproduced the candidate and exclusion hashes, counts and survivor lists for all three sampled third-level nodes. The nine sampled fourth-level nodes matched.

## Next first OR

There are 2,449 distinct first-OR truth columns when each operand may be masked by guard 32. For 1,314 columns a nonempty conjunction of the original bank dominates the first grant: its output is at least as large on every positive and at most as large on every negative. A successful separator for one of these columns would therefore give a separator with at most nineteen ORs after the fixed 17-gate prefix, already excluded by the earlier checkpoint allowing arbitrary conjunctions. Another column, rank 556, is the one exhausted above. This leaves 1,134 first columns. Of these, 170 are dominated by other still-open columns. Their exclusions are conditional on excluding their donors. It suffices to examine **964 representative first columns**. The first is **rank 3, OR(30,31)**. This is a first-OR rank; the earlier completed second-rank-3 search fixed a different first wire. The new ledger records all substitutions and checks all 520 inequalities for each. Further work should regenerate the second-OR bank for the chosen first grant. The old enumerator hard-codes (28,34).

## Reproduction

Use the research branch root and the pinned toolchain. The budgeted census records a timeout as UNKNOWN and leaves the path in the frontier. When replaying a ledger under a different CPU load, a previously timed-out node may finish. Compare completed-node digests and record resolved timeouts in a separate retry ledger.

```sh
p=research/results
run=research/order3_case35_twenty_or_continuations.py
python research/order3_case35_rank2011_pairs.py | cmp - "$p/case35-rank2011-pairs-203.json"
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Rank2011PivotHits.lean research/statements/PlaneCase35Rank2011PivotHits.txt check
python "$run" --parent "$p/case35-twenty-or-frontier-202.json" --count 91 --verify "$p/case35-next-thirds-203.json"
python "$run" --expand "$p/case35-next-thirds-203.json" --count 536 --write /tmp/fourth-or-replay.json
python "$run" --retry "$p/case35-all-fourths-203.json" --root 2011 --workers 1 --count 2 --verify "$p/case35-root2011-retry-203.json"
python "$run" --retry "$p/case35-all-fourths-203.json" --offset 2 --workers 3 --seconds 240 --count 24 --verify "$p/case35-retry-fourths-203.json"
python "$run" --expand "$p/case35-all-fourths-203.json" --count 150 --verify "$p/case35-next-fifths-203.json"
python "$run" --expand "$p/case35-retry-fourths-203.json" --count 200 --verify "$p/case35-retry-fifths-203.json"
python research/order3_case35_continuation_frontier.py "$p/case35-twenty-or-frontier-202.json" "$p"/case35-{next-thirds,all-fourths,root2011-retry,next-fifths,retry-fourths,retry-fifths}-203.json | cmp - "$p/case35-twenty-or-frontier-203.json"
python research/order3_case35_twenty_or_first_frontier.py "$p/case35-twenty-or-frontier-203.json" | cmp - "$p/case35-twenty-or-first-frontier-203.json"
PYTHONPATH=research python -m unittest discover -s research -p 'test_order3_case35*.py'
```
