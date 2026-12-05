# L-meta-2625 · Case 35, first OR ranks (12,61)

Parent research commit `b4742bd004a53b13bca3222f68c8344cd6d07136`. Fix the 17-gate prefix, 19 total guard reads and a suffix of 20 OR, 17 guard-reading AND, and nine ordinary AND gates. The first OR is wire 30 OR wire 37, the second is wire 12 OR wire 42. The ranks and 45 resulting columns were reconstructed on all 52 positive and 468 negative tests. Each subsequent OR may join two nonempty conjunctions of arbitrary available columns.

## Exhaustion of the (12,61) subtree

| Next gate | Parent nodes | Canonical OR outputs | Retained |
| --- | ---: | ---: | ---: |
| Third OR | 1 | 4,451 | 15 |
| Fourth OR | 15 | 69,164 | 4 |
| Fifth OR | 4 | 19,238 | 0 |

The four last paths ended in (2784,4017), (3768,3919), (3776,2857), and (3847,3768). For each of the 20 nodes the evasion CNF allows arbitrary legal operands, requires escape from all its packing obstructions, and rules out domination by a retained candidate. CaDiCaL returned UNSAT on all 20 formulas and Lean Std verified all 20 LRAT proofs. The intermediate 19 retained outputs gave SAT models with the dominance exclusion removed. Every model was checked clause by clause. A second run reproduced the ledger byte for byte. The ledger includes 222 one-pivot and 603 two-pivot packing certificates plus individual CNF and LRAT hashes. The computational argument relating these formulas to the circuit family uses the research encoder.

Enumeration used a 150-second wall budget per node, the clique search used at most 10,000 nodes per call, SAT used 120 seconds per query, and LRAT replay used 90 seconds per proof. No SAT or LRAT query timed out. No enumerated node was UNKNOWN.

## Necessary condition proved in Lean

At the input to the third OR, negative rows 46 and 198 each have a 19-positive packing. On the 45-wire bank consider a third grant that ORs conjunction masks a and b. If a monotone binary separator on the resulting 46 columns accepts all 52 positives, rejects those two negatives and has at most 17 OR gates remaining, both masks miss both negatives. In each packing, the two masks must each hit a single positive at different positions. Furthermore, the hit in the second packing is determined by the position in the first. In zero-based order the correspondence is

```
0 1 3 4 5 6 7 9 10 11 13 14 15 2 12 8 16 17 18
```

For an off-permutation pair of rows, their common bits are all present in at least one pivot. Every mask hitting the pair would hit that pivot. The 19 permitted pairs are individually attainable by their common masks. The finite replay leaves 171 unordered pairs of operand profiles and 538 of the 4,451 canonical OR outputs after this necessary test alone. The remaining exclusions use the individual packing and cover certificates.

```
manifest 1 94 14e9da48553b601858cb19967527c195726b871f543c44347b9909e61e43a698
ACCEPTED (check): PEqualNP.Research.PlaneCase35First12Second61OperandMatching; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2190 constants
```

The checker sources, verifier, pinned Lean 4.36.0 toolchain and definitions were matched to upstream `8467877b31bd3ecc09daef035ff445e0530cb963`. Eight existing regression tests passed. The earlier rank-(10,82) certificate ledger replayed without change. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/8467877b31bd3ecc09daef035ff445e0530cb963...seankim96:research/l-meta-2625-first12-second61-matching)

## Remaining frontier

For first rank 12 the other 229 second ranks contributed 982,813 third candidates. Second rank 397 is dominated by the now closed rank 61. After all exclusions and transfers, 216 second ranks and 2,080 continuation paths remain. Signed substitutions were replayed against all 520 rows. They reduce these paths to 846 representatives. The next fourth OR is **(12,82,2704)**. The unrestricted 63-gate question remained a conjecture in the [project map](https://data.pequalnp.com/data/map/program/meta_complexity.75f6e6434654.json) exported 2026-12-05 at 07:32 UTC. The desk issued no lease. Both #7762 and #8170 were merged with ACCEPTED comments and no outstanding review requests.

## Reproduce

From the fork with the pinned toolchain executables on PATH:

```bash
python research/order3_case35_first12_matching.py | cmp - research/results/case35-first12-r61-matching-217.json
python research/order3_case35_first10_certify.py --first-rank 12 --second-rank 61 | cmp - research/results/case35-first12-r61-proofs-217.jsonl
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35First12Second61OperandMatching.lean research/statements/PlaneCase35First12Second61OperandMatching.txt check
```
