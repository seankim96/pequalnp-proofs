# Case 35, first OR representative 1584

Assignment L-meta-2625 remains conjectural on the project map. The desk reported `not_open / set_aside`. This fork research has no lease. Upstream PRs #7762 and #8170 are merged. The account had no open upstream PRs. The starting fork commit is `efd21d736c9c4e442799a108526fa3ba5ee0d056` with 177 unresolved first-OR representatives.

## Statement and scope

Case 35 fixes 17 prefix gates, a bank of 43 wires and exactly 19 guard reads in total. Its 46-gate suffix budgets 17 guard-reading ANDs, 10 ordinary ANDs and 19 ORs. Grant the first OR representative 1584, then the second OR of bank wires 26 and 41 (zero-based). The 45 wires give 52 positive test vectors and 468 negative vectors. On the projection keeping all positives and just negative rows 46 and 48, any separating continuation already needs **at least 18 additional ORs**. The case's remaining budget is 17. The Lean inputs are the actual 45-bit projected masks. The Python script independently reconstructs them from the parent archive and confirms the rank, operands and order of the bits.

The two-pivot argument permits arbitrary sharing. Flatten all intervening ANDs into conjunctions and work backwards through a list of binary OR outputs. If an OR output is true on all selected pivots, removing that literal from each term preserves rejection on the pivots. If it is false on all of them and used, replace all terms containing it by its at most two operands. At least one term is removed, so the cover grows by at most one. Every covered positive remains covered in either step.

For pivot 46, 18 packed positives have pairwise common bits contained in that negative. No initial conjunction false on that pivot can cover two of them. The same holds for another set of 18 at pivot 48. With at most 17 ORs, both singleton bounds must be tight, forcing every OR to be false on both pivots. A joint packing of 19 positives would then require at least 19 initial conjunctions, while pullback of one output conjunction yields at most 18. This is the contradiction. No assumption bounds the number of conjunctions or their fan-out.

## Numerical transfer to other second ORs

`python research/order3_case35_grant1584_packing.py` verifies the inflated first-OR archive SHA-256 and all literal lists against the Lean source. It enumerates all 2,907 maximal second ORs in the existing relaxation. It tests the same three sets of packed positives using 153 + 153 + 171 pair conditions per representative. Two independent evaluations agree on the exact list of 2,012 passing ranks. One updates old witness masks by the added wire, the other transposes the extended bank and retests the pairwise bit inclusions. The 895 nonpassing ranks fail this specific certificate. The ledger stores all passing ranks and the counts by failed packing. These counts concern second ORs under a single first grant.

## Reproduction

Use the pinned Lean toolchain in `lean/lean-toolchain`. The script above regenerates the two-pivot certificates. For the all-row numerical searches, run the following from the repository root with the previous checkpoint.

```sh
parent=research/results/case35-grant1479-packing-168.json.gz
python research/order3_case35_first_or_batch.py "$parent" --offset 0 --limit 4 --joint --depth 6 --seconds 560 --workers 2
python research/order3_case35_first_or_batch.py "$parent" --offset 4 --limit 10 --joint --depth 6 --seconds 150 --workers 2
```

Each allowance applies separately to the primary search and independent replay for each grant. Only identical counts ending in an empty frontier qualify for numerical exclusion. A timeout in either traversal is UNKNOWN.

A second numerical pass searches for alternative flag packings on the same two pivots. A clique in the compatibility graph is a list of flags that no pivot-clean conjunction can cover in pairs. Greedy coloring supplies a branch-and-bound upper bound, with 20,000 recursion nodes allowed per graph. Another 305 ranks have explicit singleton and joint cliques. The final pass also considers negative rows 198, 200, 377 and 379 for the 590 remaining choices. It finds packing certificates for 142 additional ranks. Every new certificate is checked against the full reconstructed wire masks independently of the clique search. The disjoint counts are 2,012 + 305 + 142 = 2,459 out of 2,907. On 448 ranks the selected tests found no suitable packing. This is not a circuit witness. The ledger gives reusable flag indices, witness pivot sets and the remaining second-OR ranks. These transfer computations are numerical.

## All-row search on first ORs

Nine of the 14 distinct attempted representatives have identical empty frontiers on the primary and independent traversals. These are 1594, 1595, 1596, 1600, 1804, 1806, 1812, 1859 and 1860. Four 150-second replays (1599, 1796, 1814 and 1851) timed out after their primary passes had emptied. In the 560-second batch the worker for 1584 returned no record before the waiting pool was interrupted after both pass allowances had elapsed; its result is UNKNOWN. An isolated retry with 180 seconds per pass also returned UNKNOWN. No donor transferred an extra grant. The first-OR frontier decreases from 177 to 168, with 1584 still first. Run the three case-35 replay, residual-pivot and joint-pivot tests from the research directory to exercise the existing numerical routines.

## Lean checker verdict

`PlaneGrant1584CircuitOrLowerBound` states the 18-OR bound directly for the repository's `Circuit.eval` and `Monotone2`. It proves the translation from native circuits to normalized OR traces, including repeated inputs, free conjunctions, zero-input gates and default-false out-of-range reads. The repository checker with Lean 4.36.0 returned **ACCEPTED (check)** on the concrete statement fixture. The kernel rechecked 2,195 constants using propext, Quot.sound and Classical.choice. The research source SHA-256 is `8499a1b79c9b56f4c3f485dd8e82fc363079360f142c9d08b087a7f581bffca7`. The manifest agrees with the submitted source and all 94 upstream definition hashes. Earlier attempts included an exit-137 checker fault and a rejected statement fixture whose pattern match introduced an auxiliary declaration. The accepted fixture uses the gate-operation recursor directly.

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1584CircuitOrLowerBound.lean research/statements/PlaneGrant1584CircuitOrLowerBound.txt check
```

[One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/dcf54c5225213f256fd1cf1066f1d52db27f6f45...seankim96:research/l-meta-2625-grant1584-circuit-or-bound). The fork contribution commit is `53df884c63e81946bb47bedcf0f5638d2fd36a31`, with exactly one added Lean file against that upstream base. There is no upstream PR or project-level verdict for the unrestricted statement.

## Exact cover on the 448 residual second ORs

Two initial diagnostic runs with process memory caps of 210,000 and 150,000 KiB reached wall limits of 90 and 55 seconds before classifying a rank (UNKNOWN). The independent replay with one BLAS thread, a 90-second wall limit and ordinary process memory finished all 448. The merged reproduction script checks this calculation as well. There are six tight negative rows before the second OR: 46, 48, 198, 200, 377 and 379. For each of the 448 enlarged banks, recompute the tight rows. A 17-OR completion would have to keep every further OR false on each such row, so at most 18 jointly clean terms may be needed. Compute the exact joint minimum twice, once by extending canonical terms with the new wire, once by intersecting supports for each tight pivot. Ranks 2124, 2165, 2271 and 2277 require 21 terms. For 366 ranks the exact minimum on the tight rows is 18, and 78 ranks have no tight singleton row. This adds four numerical exclusions, bringing the count to **2,463 of 2,907**. The final 444 rank identifiers are in the ledger. Resume at first grant 1584, second rank 72; that rank has tight rows 46 and 198 and joint minimum 18.
