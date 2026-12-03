# First OR 1796 in case 35

L-meta-2625 remained conjectural in the [13:32 UTC map on 3 December 2026](https://data.pequalnp.com/data/map/overview.33e1bbfa2c7d.json). The desk returned `not_open / set_aside`. No lease was acquired, renewed or released. The seankim96 account had no open upstream PRs. Both #7762 and #8170 had accepted intake and were merged with no review requests for changes. At entry the fork had 223 branch heads. The preceding research checkpoint was `d4825030fe325e45d20cd3176f1fcbcdb264394d`.

## Exhausted second OR choices

The prefix uses 17 gates and exposes 43 wires. The case budgets 19 guard reads in total, 17 guard-reading ANDs, 10 other ANDs and 19 ORs in the 46-gate suffix. Allow unlimited ANDs and sharing. The first OR representative 1796 equals wire 10 OR wire 42 on the 52 positive and 468 negative rows. At that point 22 individual negatives have cover number 18, ruling out completion without another OR. Signed dominance over pairs of conjunctions leaves 3,049 maximal second ORs. After granting one, at most 17 ORs remain.

| Disjoint numerical exclusion | Second choices | Check |
|---|---:|---|
| Simultaneous cover | 3,027 | Exact cover on every negative whose individual cover number remains 18. Canonical conjunction cover and direct wire-mask DP agree on a minimum above 18. |
| Exchange of the first two ORs | 7 | The second word equals a previously excluded first word on all 520 rows. Recreate OR 1796 from original wires 10 and 42 in the next slot and swap references. |
| Projected continuation search | 15 | Keep all positives and the 48 negatives with highest individual costs, breaking ties by row index. Two enumerators agree on the nonempty first frontier and empty second frontier for every rank. |

The exchanges include **second rank 616 to first rank 1599**, using the previous run's new result. Exact DP used four workers and no deadline. Projected search used five workers, an 850 MiB address-space cap per worker, depth at most four and 20 seconds separately per primary traversal and replay. Row selection is outside the timed traversal. Initial individual cover maxima exceeded the depth cap. No search timed out. The full recomputation reproduced every ledger entry. Numerical verdict for this first choice is **EXCLUDED**. The cumulative first-rank list has 165 entries starting with 1814. Unrestricted 63-gate existence is still open.

## Conjunction envelopes for auxiliary inputs

Fix the 44 wires after OR 1796 and negative rows 258 and 293. Suppose a new input wire admits a conjunction of the 44 wires with these two properties. On positives the conjunction is true whenever the new wire is true. On the two negatives the new wire is true whenever the conjunction is true. A monotone circuit accepting the 52 positives and rejecting both negatives still needs at least 18 ORs after adding this wire. The circuit can share intermediates and use arbitrary numbers of AND gates.

Replacing the auxiliary wire by the conjunction preserves success by monotonicity in opposite directions on the two row classes. On each negative, 18 packed positives force all 17 ORs of a hypothetical short circuit to be false there. Pulling back through those ORs would cover the joint packing of 19 positives by at most 18 conjunctions. A single conjunction rejecting both negatives can cover at most one packed positive.

For each maximal second word the audit intersects all base wires that are true on every positive it accepts. This is the smallest positive-compatible conjunction by truth set, so testing its negative bits decides whether a witness exists. Exactly **890** ranks admit witnesses, including the 810 that admit the empty conjunction. These ranks are included in the numerical count above. The ledger stores each factor list. The finite packing discovery used at most 20,000 clique-search nodes per graph. The compiled theorem checks concrete packing witnesses directly. The correspondence between ranked words and native Lean row literals is checked separately in Python.

## Checks

From the cumulative branch root:

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1796-complete-173.json.gz --recompute
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1796ConjunctionEnvelope.lean research/statements/PlaneGrant1796ConjunctionEnvelope.txt check
```

The ledger also stores the two archive checksums, the ordered bank checksum, all 3,049 residual records, seven exchange donors, all 15 projections and both frontier histories. Timeout verdict is UNKNOWN. Three regression tests passed. The previous checkpoint also passes the updated audit.

The pinned Lean 4.36.0 repository checker returned **ACCEPTED (check)** for the research statement. It kernel-rechecked 2,202 constants using propext, Quot.sound and Classical.choice. All 94 definition hashes matched upstream `2385825e0317877621c68d3177b1888e8fa96e5d`. The proof source matched the manifest and the single-file comparison. The unit remains set aside and the statement is a restricted lower bound, so no upstream PR was opened. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/2385825e0317877621c68d3177b1888e8fa96e5d...seankim96:research/l-meta-2625-grant1796-conjunction-envelope), commit `1d61cbc4c037cb1c0b1c8f429b2127ce219a3641`.

A third replay removed simultaneous-cover factorization and the residual-row optimization from the replay algorithm. All 15 ranks again produced the recorded frontier sizes. It used two workers, 850 MiB each, and a separate 45-second limit per rank. Add `--raw-replay` to the audit command to reproduce it.
