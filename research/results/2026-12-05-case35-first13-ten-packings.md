# L-meta-2625 · Case 35, first OR rank 13

Continues `54e5f215ee8f708d6c5020ec48a339423212c2a9`. Fix the 17-gate prefix, 19 guard reads in total and a suffix inventory of 20 OR, 17 guard-reading AND and nine ordinary AND gates. All ranks use the same 52 positive and 468 negative rows as the preceding checkpoint. The continuation model allows each subsequent OR to join two nonempty conjunctions of available columns.

## The fourth OR below (13,82,2640)

Rank 13 is wire 31 OR wire 37. Rank 82 adds wire 0 OR wire 12. Of 4,291 canonical third ORs, only rank 2640 remained: wire 13 OR wire 42. All 4,370 canonical fourth ORs were excluded. Each of the 46 packing certificates at the third gate and 44 at the fourth was checked against the original rows. The evasion CNFs were UNSAT (6,371 variables and 59,814 clauses; 6,006 variables and 59,052 clauses). Pinned Lean Std checked both LRAT proofs. The retained third grant yielded a clause-checked SAT control when its dominance exclusion was removed. Replaying the encoder, solver and LRAT checker reproduced the ledger exactly. Enumeration, SAT and LRAT budgets were respectively 150 seconds/node, 120 seconds/query and 90 seconds/proof. Neither query timed out.

Rank 12's closure could not be transferred by a simultaneous permutation of the 520 rows and 43 bank columns taking its first grant to rank 13. The numbers of original columns intersecting the marked grants are 7 and 9. Such a permutation would preserve this number.

## A necessary condition certified in Lean

On the resulting 46-wire bank, suppose a fourth OR of conjunction masks a and b leaves a binary monotone circuit with at most 16 ORs that accepts the 52 positives and rejects negative rows 46 and 198. An 18-positive packing against either pivot forces each operand to hit exactly one packed row, the two hits to be distinct, and the operands to miss the pivot. Two initial packings restrict each mask to 160 candidates. For a candidate, look for an 18-clique consisting entirely of positive rows it misses. Such a clique supplies another necessary packing and excludes the candidate. The search added seven packings at pivot 46 and one at pivot 198. The ten packings force both operands into the explicit 51-mask list and require distinct hits in every packing. The proof derives the slot requirement from the OR budget and checks the finite list reduction in Lean.

Independent replay used a budget of 10,000 search nodes per clique query (8 FOUND, 105 NO_PACK, 0 UNKNOWN). Testing the 51 masks in pairs against the slots gave 1,178 unordered pairs and 307 distinct outputs on the 520 rows. Exactly 17 of the 44 recorded fourth-gate certificates suffice to exclude all 307 words. Seventeen explicit words have pairwise disjoint nonempty sets of covering certificates, proving that this cover is minimum within the recorded family. The 11 single-pivot certificates cover none of the 307; the minimum cover uses two-pivot certificates. The ledger includes the selected certificate indices and both sets of witnesses. The checked theorem is the necessary condition; exhaustion of the subtree additionally uses the research encoding and certificate replay.

```
manifest 1 94 b01361148af8720f26d452e23ecfc3f597777efd8fbdd5b66fd18639ce61c625
ACCEPTED (check): PEqualNP.Research.PlaneCase35TenPackingMenu; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2265 constants
```

The first verifier process exited 137 without a verdict. The statement stayed identical. Splitting the ten packing checks and the mask exclusions yielded the recorded verifier verdict above. The checker sources, verifier, definition tree, dependency manifest and Lean 4.36.0 toolchain pin were compared with upstream `e1715605f8ccddc38037437ffa383730ad66ce4c`. Eight Case 35 regression tests passed. [Single-file Lean comparison](https://github.com/open-goat/pequalnp-proofs/compare/e1715605f8ccddc38037437ffa383730ad66ce4c...seankim96:research/l-meta-2625-first13-ten-packings).

## Broader frontier

The batches below start from the 846 representatives in the preceding checkpoint. The focused certificate run above overlaps this census. Each representative had a 150-second wall-clock budget. The batches used eight workers and at most 100 starting representatives each. The transfer replay reconstitutes the candidate banks on all 520 rows. Enumeration totals count candidates separately at each node.

| Next OR | Nodes | Canonical outputs across nodes | Retained children | UNKNOWN |
| --- | ---: | ---: | ---: | ---: |
| fourths | 846 | 3,657,941 | 161 | 0 |
| fifths | 161 | 729,882 | 0 | 0 |

Replaying the 520-row transfers leaves no continuation of rank 13. Newly closed first ranks: [13]. The global first menu retains 1,115 indices, 956 representatives and 159 substitutions. Next is first rank 14. Of its 2,512 second candidates, 247 remain, with 225 representatives. Resume at **(14,32)**, third OR.

The project [map](https://data.pequalnp.com/data/map/program/meta_complexity.11d097ebca77.json) records the unrestricted question as a conjecture. The desk issued no lease. PRs #7762 and #8170 were merged with ACCEPTED comments. No actionable reviews and no new upstream PR. The one-file contribution is preserved on the fork.

## Reproduce

```bash
python research/order3_case35_first10_certify.py --first-rank 13 --second-rank 82 | cmp - research/results/case35-first13-r82-proofs-220.jsonl
python research/order3_case35_first13_ten_packings.py | cmp - research/results/case35-first13-r82-menu-220.json
# Merge completed batches and then update the first-OR frontier.
python research/order3_case35_continuation_frontier.py research/results/case35-first13-frontier-219.json research/results/case35-first13-fourths-[0-8]-220.json research/results/case35-first13-fifths-[0-8]-220.json research/results/case35-first13-reps-219.json | cmp - research/results/case35-first13-final-220.json
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35TenPackingMenu.lean research/statements/PlaneCase35TenPackingMenu.txt check
```
