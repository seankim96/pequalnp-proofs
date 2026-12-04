# L-meta-2625 · Case 35 · Rank 619 circuit lower bound

Parent checkpoint `6e2fe2eb6f4e20e284a08310014a48563217e99d` left 195 second grants, beginning with rank 619. Fix the same 17-gate prefix, 19 guard reads overall and the 46-gate suffix allocation of 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. Its first suffix OR is OR(28,34). After two grants the enumerator allows arbitrary conjunctions and fan-out at zero OR cost, with 18 ORs left. All search passes use 52 positive and 468 negative rows.

## A circuit-level obstruction

Rank 619 is OR(15,22). At third rank 2151 the additional available wire equals `(wire 8 AND wire 25) OR (wire 26 AND wire 41)` on the entire test bank. Give that wire to the suffix and allow it to use any of the 46 prepared inputs. A monotone fan-in-two separator on even the 52 positives and negative rows 41 and 47 **requires at least 18 more OR gates**. Only 17 are available. The theorem imposes no bound on AND gates and allows sharing.

The Lean statement constructs the first 19 gates on each raw 26-bit input, keeps the resulting wires, and appends the third grant. Two 18-flag packings force every OR in a putative 17-OR suffix to be false at each individual negative pivot. A joint 19-flag packing then exceeds the capacity of that all-false OR signature. Each pairwise incompatibility is checked on the actual prepared input masks. The packing search had 5,000 graph nodes per call. The Lean kernel verifies the masks, their image under preparation, the finite certificates, the signature argument and its application to the repository's Circuit.eval semantics. The Python replay independently compares bitwise evaluation on all 520 rows. The identification of the input lists and enumerator ranks with the project test generator is computational.

`PlaneCase35Rank619CircuitBound` returned **ACCEPTED (check)** under pinned Lean 4.36.0. The kernel rechecked 2,205 constants. The manifest matched this source and all 94 definition modules at upstream `6b3960c11adfbfbb4e457d3829baab394aadc73c`. Its proof specializes the signature-capacity argument from the earlier fork work and packages the required declarations in one standalone file. [Checked one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/6b3960c11adfbfbb4e457d3829baab394aadc73c...seankim96:research/l-meta-2625-rank619-circuit-bound).

The project map still listed the unrestricted 63-gate existence statement as a conjecture on 4 December. The desk issued no lease for L-meta-2625. The result above is a restricted OR lower bound. The two existing PRs 7762 and 8170 are merged with no outstanding changes, and the account has no open PRs in the upstream repository.

## Continuation census

Of the first 40 outstanding second grants, 38 were completely discharged by the third, fourth or fifth OR pass for smaller frontiers. Rank 619 has 4,302 canonical third choices. Its three surviving third ranks were 2649, 3607 and 3624. They had respectively 4,382, 4,641 and 4,384 fourth choices, all excluded. This computational closure of rank 619 has wider scope than the single Lean theorem. Ranks 770 and 791 each had 444 surviving third choices. They agree on all positives; on 78 negatives, 770 returns false where 791 returns true. The first 48 third choices of 770 were all closed by examining 203,572 fourth choices.

The next-OR enumeration uses the [joint pivot cover argument](2026-12-04-case35-twenty-or-second-grants.md), with 90 seconds per node on four workers. A timeout is recorded as UNKNOWN and retained as an outstanding path. Each joint exclusion is independently checked by selecting a false factor for every tight pivot. Complete stage records carry choice and exclusion digests. The entire initial 40-node census was reproduced. The audit sample includes the first and last completed node per stage, every 64th such node and every node of root 619. The five existing case-35 regression tests passed.

To replay the first passes from the repository root:

```sh
python research/order3_case35_twenty_or_continuations.py --parent research/results/case35-twenty-or-frontier-198.json --count 40 --verify research/results/case35-next-thirds-199.json
python research/order3_case35_twenty_or_continuations.py --expand research/results/case35-next-thirds-199.json --max-children 32 --count 9999 --verify research/results/case35-next-fourths-199.json
python research/order3_case35_twenty_or_continuations.py --expand research/results/case35-next-fourths-199.json --max-children 24 --count 350 --verify research/results/case35-next-fifths-199.json
python research/order3_case35_twenty_or_continuations.py --expand research/results/case35-next-thirds-199.json --root 770 --count 48 --verify research/results/case35-rank770-fourths-199.json
python research/order3_case35_twenty_or_continuations.py --expand research/results/case35-next-thirds-199.json --root 770 --offset 48 --count 396 --verify research/results/case35-rank770-fourths-rest-199.json
python research/order3_case35_rank619_packing.py | cmp - research/results/case35-rank619-packing-199.json
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Rank619CircuitBound.lean research/statements/PlaneCase35Rank619CircuitBound.txt check
```

The remaining 396 rank-770 third nodes gave 1,692,765 fourth choices and 90 survivors. Their 406,092 fifth choices all failed. A signed substitution on all 520 rows then closed rank 791 with donor 770 and no other factors. The resulting checkpoint excludes all 40 selected second grants, reducing 195 outstanding roots to 155. The next root is rank 1577. Across the six stages, 833 jobs completed and 3,610,474 choices were examined, with zero UNKNOWN jobs. Counts refer to choices at the recorded nodes, not unique unrestricted circuits. The unrestricted 63-gate question remains open.

To replay the final pass and reconstruct the checkpoint (Bash):

```sh
python research/order3_case35_twenty_or_continuations.py --expand research/results/case35-rank770-fourths-rest-199.json --count 90 --verify research/results/case35-rank770-fifths-199.json
python research/order3_case35_continuation_frontier.py research/results/case35-twenty-or-frontier-198.json research/results/case35-next-{thirds,fourths,fifths}-199.json research/results/case35-rank770-{fourths,fourths-rest,fifths}-199.json | cmp - research/results/case35-twenty-or-frontier-199.json
```
