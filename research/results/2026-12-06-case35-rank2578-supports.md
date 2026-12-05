# L-meta-2625 · Case 35 after OR choices (14,169,2578)

Parent `360d1a8c0c8fae9a2429b8c053602e6a8fa7202c`. The 6 December 00:23 KST [project export](https://data.pequalnp.com/data/map/program/meta_complexity.8c4238f51e7d.json) marks the unrestricted 63-gate target as a conjecture. New standard assignments were paused with zero leases held. Upstream #7762 and #8170 were merged with accepted checks and no outstanding reviews. There were zero open upstream PRs from this account.

Fix Case 35's 17-gate prefix, 19 total guard reads and the suffix inventory of 20 OR gates, 17 guard-reading AND gates and nine ordinary AND gates. Zero-based OR ranks 14, 169 and 2578 add wires 36 OR 37, 8 OR 43, and 13 OR 42. With these three OR outputs included, the bank offers 46 wires.

## Which subsets of the 46 wires can separate the rows?

A support S is a set of wires made available to a monotone Boolean function. It may use arbitrary fan-out and any number of gates. For a positive row p and negative row n, write d for the wires true in p and false in n. If S misses d, the projection of p lies below the projection of n. Monotonicity prevents accepting p and rejecting n. Conversely, if S meets every d, the upward closure of the projected positive rows accepts all positives and rejects all negatives.

The single-file theorem uses the concrete list of 213 possible differences and 30 inclusion-minimal differences. Its row hypotheses state that every directed difference belongs to the former and every minimal difference occurs. Under these hypotheses, for **every** 46-bit selection S, a monotone separator exists exactly when S contains at least one of the 52 explicit base masks. The proof constructs the upward closure for the sufficient direction. The finite mask equivalence is checked in Lean. Identifying the bank and the difference lists with the project's 520 rows is separately replayed from the original prefix and ranks.

The replay checks all 52 × 468 = 24,336 positive-negative pairs, records a witness pair for each minimal difference and computes all inclusion-minimal hitting sets. Every proposed base separates the rows and deleting any selected wire destroys separation. An independent enumeration of all 16,384 assignments to the 14 residual bits recovers the identical antichain.

| Number of wires | Inclusion-minimal supports |
|---:|---:|
| 26 | 8 |
| 27 | 4 |
| 28 | 20 |
| 29 | 20 |

The 22 wires 1–6, 9–12 and 14–25 are compulsory. A minimum support also contains wire 0 and exactly one wire from each of {7,42}, {8,44} and {13,45}. To see the lower bound directly, four disjoint additional obligations are {0,38}, {7,42}, {8,44} and {13,30,45}. Equality allows one wire in each. The obligation {13,31,45} then excludes choice 30, and {0,26,30} forces choice 0. Wire 0 is compulsory at size 26, while some larger inclusion-minimal supports omit it. In particular 26 wires suffice for unrestricted-size monotone separation on this finite bank.

The support result also constrains gates in the output cone. A connected binary cone with g gates and k distinct input wires has at least g+k−1 edges and at most 2g, giving g ≥ k−1. Here it needs at least 25 further gates; a continuation using at most 17 further ORs needs at least eight ANDs in its output cone. This elementary count uses the support classification; the recorded Lean statement itself concerns existence of a separator. The unrestricted 63-gate question remains open.

## Lean verdict

`ACCEPTED (check): PEqualNP.Research.PlaneCase35Rank2578SupportClassification; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 2155 constants`. The manifest matched the proof source and all 94 pinned definition files. The initially compiled bit-vector tactic proof was rejected for native evaluation axioms. The checked version proves completeness by extending hitting sets one blocker at a time, verifying each layer by kernel reduction. The reverse direction checks every listed base against all blockers. The project desk had paused new assignments, with no lease held or available for submitting a cut. The one-file fork branch is `research/l-meta-2625-rank2578-supports`.

## Continuation checks

| Evasion query | Canonical candidates | Survivors | Variables | Clauses | Result |
|---|---:|---:|---:|---:|---|
| Third OR after (14,169) | 4,206 | 1, rank 2578 | 7,796 | 66,042 | UNSAT, LRAT verified |
| Fourth OR after (14,169,2578) | 4,285 | 0 | 7,552 | 66,276 | UNSAT, LRAT verified |

The third evasion CNF excludes outputs dominated by the survivor. Its fixed-survivor control without the exclusion was SAT, and the model satisfied every clause. Independent reconstruction of each canonical menu confirmed the parent and survivor sets. Both enumerations reproduced, and a second certificate run reproduced the ledger byte for byte. The budget was 150 seconds per enumeration node, 10,000 nodes per clique search, 120 seconds per CaDiCaL query and 90 seconds per Lean Std LRAT check. No search timeout occurred. A timeout is UNKNOWN. Eight Case 35 regression tests passed.

Removing second rank 169 and applying the recorded dependencies leaves 228 second ranks, 2,111 paths, 848 representatives and 1,263 conditional transfers. All corresponding substitutions were audited on every row. Next fourth-OR representative is **(14,171,2708)**.

## Reproduce

With the pinned Lean 4.36.0 binaries on PATH:

```sh
p=research/results
python research/order3_case35_rank2578_supports.py | cmp - "$p/case35-first14-r169-supports-225.json"
python research/order3_case35_first10_certify.py --first-rank 14 --second-rank 169 | cmp - "$p/case35-first14-r169-proofs-225.jsonl"
python research/order3_case35_continuation_frontier.py "$p/case35-first14-frontier-224.json" "$p/case35-first14-r169-fourths-225.json" "$p/case35-first14-reps-224.json" | cmp - "$p/case35-first14-frontier-225.json"
python research/order3_case35_third_representatives.py "$p/case35-first14-frontier-225.json" | cmp - "$p/case35-first14-reps-225.json"
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Rank2578SupportClassification.lean research/statements/PlaneCase35Rank2578SupportClassification.txt check
```
