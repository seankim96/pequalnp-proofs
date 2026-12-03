# Case 35 simultaneous pivot covers

Assignment L-meta-2625. Parent checkpoint e3e700be32813518efee5dcad3a20fcdd15da5ad had 563 unresolved representatives among 2,905 first-OR grants. The [project map](https://data.pequalnp.com/data/map/overview.5fa659587a3e.json) still lists the assignment as a conjecture. The desk reported set_aside with three live reductions, no open PR for the unit and no checked or withdrawn result. No lease was acquired. Checked 214 fork heads and the account's open PRs. Both #7762 and #8170 have merged.

## Model and bound

Case 35 fixes a 17-gate prefix with 43 available wires and 19 guard reads. Its 46-gate suffix has 17 guard-reading ANDs, 10 other ANDs and 19 ORs. Grant the first suffix OR, allow arbitrary further conjunctions for free and allow fan-out. The remaining budget is 18 binary ORs. All 52 positive and 468 negative rows are used.

At a negative row, the initial cover number is the minimum number of row-false wires covering every positive. A free conjunction false there is dominated on the positives by any one of its row-false factors. Adding a binary OR reduces the cover number by at most one, by substituting the two operand conjunctions, and a row-true OR cannot improve it at all. The successful final cover number is one. Therefore, if the current number is exactly one plus the remaining OR budget, every remaining OR must be false on that row. This applies simultaneously to every tight row.

For this set of tight rows, compute the minimum number of initial conjunctions, each false on *all* the tight rows, covering all positives. It must be at most one plus the OR budget. To pull a final cover back past a gate, keep terms that do not use the gate. If some terms use the gate, replace all of those terms at once by its two operands. This preserves coverage, adds at most one term, and both operands are false on all tight rows. The proof permits shared subcircuits. If the budget is q and the joint minimum is exactly q+1, after choosing the first OR z a valid cover over the enlarged bank would need at most q terms. At least one would have to use z. Consequently at most q-1 terms of the current bank must already cover all flags missed by z.

The Lean theorem formalizes the backward cover bound for any set of negative rows, any bank and any number of binary ORs with pivot-false operands. The single-row charging argument, tight-row selection, circuit normalization and the finite searches are not statements of this theorem.

## Checks and budgets

The root audit classified all 563 indices with complete exact dynamic programs and no cutoff. The primary enumerates canonical conjunctions then solves set cover. The replay intersects one row-false factor per pivot, retains maximal supports, and solves cover recursively by the lowest remaining flag. The root audit also checks tight row membership using an independent recomputation on the enlarged bank. The two covers agree on every index with tight rows. Of the 563 indices, 90 have no tight pivot, 295 have minimum 19, 10 have minimum 20, 28 have minimum 21, and 140 have minimum 22. Thus the 19-term limit excludes 178 at the root. For example, representative 1211 needs 22 terms on rows 46, 48, 198, 200, 377 and 379.

The depth-5 joint search tried the first 100 remaining indices with four workers and 18 seconds per primary search or replay. 88 reached a matching empty frontier. The other 12 timed out. The 88 include 34 outside the 178 root exclusions. Candidate 1207 reached 226, 205 and zero successor banks in both joint traversals. The original depth-6 traversal independently excluded 1207 with counts 226, 1772, 2370, 277 and zero (two workers for two jobs, 300 seconds per pass). Candidate 1201 timed out on its 300-second original replay. The joint retry at depth 6 gave 1201 and 1208 150 seconds per pass each, with two workers. Both primary frontiers emptied, but both replays timed out. Their verdict is UNKNOWN.

A regression enumerates every four-wire multiset of five-row Boolean columns, selects banks tight at both negative rows for one remaining OR, and compares the pruned search with exhaustive generation of all circuits with one OR. It exercises both satisfiable and impossible banks. The older regression checks the no-tight-row branch.

**212 distinct candidates excluded, 351 still unresolved.** Checked signed transfers from every excluded concrete grant and found no additional exclusion. Next index 1201. The unrestricted 63-gate question remains open. The numerical results describe this fixed-prefix branch; no new unrestricted lower bound or circuit witness follows.

The compressed ledger `case35-joint-pivots-166.json.gz` includes the hashed parent, the index, tight rows and joint minimum (null if no tight rows), all attempts with their budgets, primary/replay counts when completed, and remaining indices. From the fork root:

```sh
python research/order3_case35_joint_pivot_roots.py research/results/case35-joint-grants-165.json.gz
python research/test_order3_case35_joint_pivots.py
python research/test_order3_case35_grant_replay.py
python research/order3_case35_first_or_batch.py research/results/case35-joint-grants-165.json.gz --joint --limit 100 --seconds 18 --depth 5 --workers 4
python research/order3_case35_first_or_batch.py research/results/case35-joint-grants-165.json.gz --indices 1201 1207 --seconds 300 --depth 6 --workers 2
python research/order3_case35_first_or_batch.py research/results/case35-joint-grants-165.json.gz --joint --indices 1201 1208 --seconds 150 --depth 6 --workers 2
```

## Lean verdict

The pinned Lean 4.36.0 checker returned **ACCEPTED (check)** for PEqualNP.Research.PlaneSimultaneousPivotCover and rechecked 2,154 constants using Classical.choice, propext and Quot.sound. Its research source hash matches the fork file. All 94 definition-file hashes match upstream commit 9a840c4ad3b8dc9d6f516b2582efb82993b5efa4. Reproduce with `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSimultaneousPivotCover.lean research/statements/PlaneSimultaneousPivotCover.txt check`. The research statement fixture is on the cumulative fork. The desk unit is set aside and already has three live reductions. The one-file proof is preserved in [the upstream comparison](https://github.com/open-goat/pequalnp-proofs/compare/9a840c4ad3b8dc9d6f516b2582efb82993b5efa4...seankim96:research/l-meta-2625-simultaneous-pivot-cover), fork commit a1fd5cbfc28446c9fb079fe8ccbb1f5a9321f63a.
