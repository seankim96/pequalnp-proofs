# L-meta-2625 · 33 second ORs excluded after OR(28,34)

Parent research commit `f08d3269160aaf4909ef7f53f9073139ace1d7b1` left 228 second truth columns. This run closes the first 32 of that list, beginning at rank 71 and ending at rank 602. A final transfer excludes rank 613 as well: on all 520 rows the already excluded second grant 591 is at least as good on positives and no worse on negatives. The two columns agree on all positives; 591 removes 78 negative hits. Substituting this wire in a monotone suffix preserves separation without using an extra OR. No other remaining root passed this single-donor test. There are 195 unresolved columns, beginning at **619**. The complete ranks and evidence hashes are in [the checkpoint](case35-twenty-or-frontier-198.json).

Case 35 fixes 17 gates, 19 total guard reads, and a suffix of 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. The first suffix OR is OR(28,34). After fixing the second OR, the search permits unlimited conjunctions and reuse and counts only the 18 remaining ORs. All 52 positive and 468 negative rows are used. A circuit with fewer ORs is also covered: at each expanded node a negative-row cover larger than one forces a further OR.

| Next OR | Parent banks | Candidate truth columns summed over parents | Survived |
| --- | ---: | ---: | ---: |
| Third | 32 | 135,637 | 180 |
| Fourth | 180 | 793,249 | 20 |
| Fifth | 20 | 91,488 | 0 |

Operands are realizable canonical conjunctions. Replacing a conjunction by the strongest one with the same positive support can only improve a separator on the negative tests. Thus examining their unions includes an optimistic choice for every possible next OR. A pivot-false input cover can shrink by at most one per OR. If it is tight then every remaining OR must be false on that pivot. A joint conjunction cover for all such pivots must fit in one plus the remaining OR count. Failed single-pivot bounds are checked on the extended bank, and joint exclusions are replayed with a second algorithm that selects a false factor per pivot. See the [previous case analysis](2026-12-04-case35-twenty-or-second-grants.md) for the backward-cover argument. Each search node has a 90-second wall limit, with four workers. No node timed out. Full reruns reproduced all three ledgers, and the five case-35 regression tests passed. Numerical totals are branch-local and can count the same truth column under different parents.

## Rank 71 and its Lean certificate

Rank 71 is OR(0,42). All 4,362 third-OR candidates fail the joint bound. For a concrete kernel check, take third rank 2181 in the sorted canonical-union list. With 17 ORs remaining, negative pivots 44, 46 and 48 each have a packing of 18 positive flags. A packing of 19 flags over all three gives the contradiction with the joint limit of 18. The packing script finds cliques with at most 5,000 search nodes per graph, rechecks each pair by scanning the physical wires, and verifies every numeric row signature in the Lean source. The full 4,362-case sweep is a numerical exclusion.

The one-file theorem `PlaneCase35Rank71Packing` proves on the selected row signatures that each singleton-pivot example admits no 17-term conjunction cover and that the three-pivot example admits no 18-term cover. The finite pairwise compatibility tests are kernel-evaluated. The proof assigns one accepting term to each flag and uses injectivity into the term indices to derive a contradiction. Extraction of the row signatures from the case-35 circuit bank is checked by Python. The separate theorem `PlaneJointCoverColouring` characterizes a family of k conjunctions by a colouring of positive rows with k colours: for each colour and negative row, a bank factor rejects that row and accepts the whole colour class.

## Replay

Run at the research branch root. Set PATH to the toolchain in `lean/lean-toolchain`.

```sh
python research/order3_case35_twenty_or_continuations.py --count 32 --verify research/results/case35-next-thirds-198.json
python research/order3_case35_twenty_or_continuations.py --expand research/results/case35-next-thirds-198.json --count 9999 --verify research/results/case35-next-fourths-198.json
python research/order3_case35_twenty_or_continuations.py --expand research/results/case35-next-fourths-198.json --count 128 --verify research/results/case35-next-fifths-198.json
python research/order3_case35_continuation_frontier.py research/results/case35-twenty-or-frontier-197.json research/results/case35-next-{thirds,fourths,fifths}-198.json | cmp - research/results/case35-twenty-or-frontier-198.json
python research/order3_case35_rank71_packing.py | cmp - research/results/case35-rank71-packing-198.json
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneJointCoverColouring.lean research/statements/PlaneJointCoverColouring.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Rank71Packing.lean research/statements/PlaneCase35Rank71Packing.txt check
```

The 4 December project map still lists L-meta-2625 as a conjecture. Its posted statement asks for a circuit of at most 63 gates. The desk issued no lease for this unit. The fork records supporting theorems and finite exclusions for a fixed prefix. Upstream PRs 7762 and 8170 are merged, with no requested changes, and the account had no open upstream PR.

Both files returned **ACCEPTED (check)** with Lean 4.36.0 at upstream `b4c57d0290b166d979f9c5e111870437386e1a06`. The kernel rechecked 2,161 constants for the [rank-71 packing](https://github.com/open-goat/pequalnp-proofs/compare/b4c57d0290b166d979f9c5e111870437386e1a06...seankim96:research/l-meta-2625-rank71-packing) and 2,147 for the [colouring equivalence](https://github.com/open-goat/pequalnp-proofs/compare/b4c57d0290b166d979f9c5e111870437386e1a06...seankim96:research/l-meta-2625-joint-cover-colouring). Both manifests matched the respective source and 94 upstream definition modules. The initial external packing statement used local names the checker cannot elaborate. The recorded final statement expands these definitions and passed. Each prepared branch differs from the checked upstream base by one file.
