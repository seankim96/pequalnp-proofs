# L-meta-2625 · Case 35 at OR ranks (13,61)

Continue from `15584e85b76d488add02312a446ff624632dc625`. On all 52 positive and 468 negative tests the first grant at rank 13 is wire 31 OR wire 37; the second at rank 61 is wire 12 OR wire 42. Fix the Case 35 prefix of 17 gates, 19 total guard reads and the suffix inventory of 20 OR, 17 guard-reading AND and nine ordinary AND gates. The continuation search relaxes each next OR to a union of two conjunctions of available wires.

| Gate | Nodes | Canonical outputs | Retained |
| --- | ---: | ---: | ---: |
| Third OR | 1 | 4,364 | 15 |
| Fourth OR | 15 | 67,835 | 2 |
| Fifth OR | 2 | 9,806 | 0 |

The final two branches were (13,61,2718,3934) and (13,61,3697,2790). All 18 CNFs asking for a grant that escapes the certified packing obstructions and the retained dominance regions were UNSAT. Pinned Lean Std verified all 18 LRAT proofs. Removing the dominance exclusion and fixing each retained grant produced 17 clause-checked SAT controls. These controls concern intermediate grants. They do not construct a 63-gate separator. The ledger records 198 single-pivot and 543 double-pivot certificates and the SHA-256 fingerprints of each CNF and proof. A second run reproduced it byte for byte. Wall budgets were 150 seconds per enumeration node, 120 seconds per SAT call and 90 seconds per LRAT replay, with 10,000 nodes per clique search. No target node timed out.

## Lean result

The 45-wire bank before the third grant has two tight packings of 19 positives against negative rows 46 and 198. Given at most 17 further ORs in a binary monotone separator after the grant, each operand misses both pivots and hits exactly one positive slot per packing. The two operands hit different slots in each packing. Each operand's ordered slots must be in a concrete list of 20 pairs out of 361. In zero-based indexing, slot 18 of the first packing may pair with slot 14 or 18 of the second. Every other first slot has one possible partner. This is a necessary condition for a separator.

The independent finite replay constructs a compatible conjunction for each allowed pair. It enumerates all 152 raw operand masks that pass the two-pivot test, 9,860 unordered operand pairs in distinct slots and 929 resulting raw outputs on the 520 rows. Of those outputs, exactly the 15 retained canonical words escaped the third-gate packing certificates. The 18 CNFs and the complete subtree closure use the research encoding in addition to the kernel-checked slot theorem.

```
manifest 1 94 1ef7926024450ad0e5c59ab317dbc6a2c1c0b4af0cb902c786440f82f0d3d8f6
ACCEPTED (check): PEqualNP.Research.PlaneCase35First13Second61Profiles; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2190 constants
```

The verifier, definitions root, two checker source files, toolchain pin and dependency manifest matched upstream `9b41cb045f4d5b1f66dad313dcbc1192e96585df`. Eight Case 35 regression tests passed. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/9b41cb045f4d5b1f66dad313dcbc1192e96585df...seankim96:research/l-meta-2625-first13-second61-profiles).

## Continue from this frontier

The other 229 second ranks generated 963,735 third candidates, with 0 UNKNOWN nodes. After the recorded exclusions and signed dominance transfers, 216 second ranks and 2,080 continuation paths remain. The transfers reduce these to 846 representatives. Resume at **(13,82,2640)** and inspect its fourth OR. Rank 13 as a whole remains open.

Project map [snapshot](https://data.pequalnp.com/data/map/program/meta_complexity.e9740f75d0bd.json) still marks L-meta-2625 as a conjecture. No desk lease was issued, renewed or released. Existing PRs #7762 and #8170 were merged with ACCEPTED checker comments and no review requests. The single-file branch is prepared on the fork. No new upstream PR was filed.

## Reproduce

```bash
python research/order3_case35_first10_certify.py --first-rank 13 --second-rank 61 | cmp - research/results/case35-first13-r61-proofs-219.jsonl
python research/order3_case35_first13_profiles.py | cmp - research/results/case35-first13-r61-profiles-219.json
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35First13Second61Profiles.lean research/statements/PlaneCase35First13Second61Profiles.txt check
```
