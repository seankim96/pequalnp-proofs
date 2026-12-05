# L-meta-2625 · Case 35, first OR rank 12

Continues `ada09a06ca7b06850592270ef501c38b2b74a925`. Fix the 17-gate Case 35 prefix, 19 total guard reads and a suffix of 20 OR, 17 guard-reading AND and nine ordinary AND gates. All ranks use the existing order on outputs evaluated on the 52 positive and 468 negative tests. The computational searches use the repository's relaxed OR-of-two-conjunctions continuation model.

## Target subtree (12,82)

The first two new wires are wire 30 OR wire 37 and wire 0 OR wire 12. The third OR had 4,376 canonical outputs. The packing and signed-dominance screen retained only rank 2704, wire 13 OR wire 42. Its 4,455 fourth-OR candidates left zero. At the third gate the proof-producing CNF ruled out evasion outside the retained output's dominance region (6,353 variables, 59,740 clauses). At the fourth it ruled out all evasion (6,006 variables, 59,052 clauses). Both formulas were UNSAT, and Lean Std checked both LRAT proofs. The surviving third grant gave a SAT positive control after removing the dominance exclusion, with the model checked clause by clause. This SAT control verifies one intermediate OR output, not a 63-gate circuit.

The two nodes use 46 and 44 packing certificates respectively. Each ledger includes witnesses and the CNF and LRAT fingerprints. Re-running the encoder, SAT solver, and Lean LRAT checker reproduced the ledger byte for byte. Per-node classification allowed 150 seconds, each clique search 10,000 nodes, each SAT call 120 seconds, and each LRAT replay 90 seconds. A timeout is UNKNOWN.

## Kernel-checked necessary condition for the fourth OR

After (12,82,2704) the bank has 46 wires. Suppose the fourth OR joins two conjunction masks and the extended 47-wire bank admits a binary monotone separator with at most 16 remaining ORs accepting the 52 positive rows and rejecting negative rows 46 and 198. Both operands must lie in the stated 160-element menu, and they must hit distinct slots in each of two explicit 18-positive packings. The proof derives the packing condition from the OR budget, intersects the hit slots across the two packings and enumerates their submasks in Lean. The 160 masks have arity counts 18, 46, 55, 31, 9, 1 for arities one through six.

An independent finite replay tested every allowed unordered pair. The slot condition permits 10,690 pairs, with 1,134 distinct fourth-OR outputs on the full 520-row test set. The explicit pivot certificates exclude all 1,134. The public Lean theorem establishes the menu and slot condition. The full case exhaustion additionally uses the research encoding and packing replays.

```
manifest 1 94 5e42340e9293ab26e4083f3093179055c1bd0c1a8d6a05990533d220d3702fdc
ACCEPTED (check): PEqualNP.Research.PlaneCase35FourthOperandMenu; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2246 constants
```

The repository checker and its memory helper, verifier, definitions and toolchain pin were matched to upstream `e2d9c84a92ddd778d8e5a637a162deae3954992f`. The initial monolithic finite check ended with checker FAULT (exit 137). Factoring it over the 37 distinct row intersections produced the ACCEPTED result above. Eight existing Case 35 tests passed. The middle job in each of the 18 continuation batches reproduced its stored verdict and hashes. [Compare the one-file Lean contribution](https://github.com/open-goat/pequalnp-proofs/compare/e2d9c84a92ddd778d8e5a637a162deae3954992f...seankim96:research/l-meta-2625-first12-fourth-menu).

## First OR frontier

The following rows total the disjoint continuation batches on the 846 representative paths recorded in the prior checkpoint. Retained children are examined in the next row. The focused proof-producing run above overlaps this census.

| Next OR | Nodes | Canonical outputs over those nodes | Retained | UNKNOWN |
| --- | ---: | ---: | ---: | ---: |
| fourths | 846 | 3,727,956 | 167 | 0 |
| fifths | 167 | 770,374 | 0 | 0 |

Replaying the recorded 520-row signed substitutions leaves zero continuations for first rank 12. Updated first-rank closures: [12]. This leaves 1,116 first ranks, represented by 957 with 159 substitutions. Resume at first rank 13. Its 2,514 second outputs leave 230 candidates, with 209 representative seconds. Start at (13,61) and classify its third OR.

The unrestricted 63-gate question remains a conjecture. The project desk returned no lease for L-meta-2625. No lease was renewed or released and no upstream submission was made. PRs #7762 and #8170 were already merged, both with ACCEPTED checker comments.

## Reproduce

From the fork, with the pinned Lean 4.36.0 executables on PATH:

```bash
python research/order3_case35_first10_certify.py --first-rank 12 --second-rank 82 | cmp - research/results/case35-first12-r82-proofs-218.jsonl
python research/order3_case35_first12_fourth_menu.py | cmp - research/results/case35-first12-fourth-menu-218.json
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35FourthOperandMenu.lean research/statements/PlaneCase35FourthOperandMenu.txt check
```

Each continuation ledger records its parent and input hashes, candidate and exclusion hashes, wall-clock limit, unsolved paths and verdicts. The final frontier records the hashes of the continuation ledgers.
