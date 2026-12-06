# L-meta-2625 · Case 35 · OR ranks (14,459)

Resume from f6f2b39551912d886f0dcab139711d127490c4f9. The 04:25 UTC project export on December 6 lists 2625 as a conjecture. The desk was paused with zero leases held. This work concerns the 17-gate prefix, 19 guard reads, and a suffix consisting of 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. The screen permits free conjunctions between OR grants. It uses the canonical 52 positive and 468 negative samples.

| Fixed OR ranks | Candidate next words | Survivors | Evasion CNF variables / clauses | Certificate |
|---|---:|---|---:|---|
| 14,459 | 4,118 | 2511 | 8,064 / 67,334 | UNSAT after blocking 2511 |
| 14,459,2511 | 4,196 | none | 6,863 / 62,582 | UNSAT |

The three ORs are (36,37), (22,43) and (13,42) in wire indices. The parent positive control fixes the surviving third word and checks a SAT model against every clause. It establishes survival of that screen. The child screen excludes every fourth word. Both proof-producing CaDiCaL runs passed the pinned Lean Std LRAT checker and both records reproduced byte for byte. The budgets were 150 seconds per enumeration node, 10,000 nodes per clique search, 120 seconds per SAT call, and 90 seconds per LRAT verification. No timeout occurred. A timeout is UNKNOWN.

The frontier removes (459,2511) and its previously recorded transfers (771,2315) and (792,2315) after first rank 14. It retains 213 second ranks and 1,930 paths, consisting of 787 representatives and 1,143 conditional transfers. **Next representative (14,461,2516).** The unrestricted 63-gate question remains open.

## When do pairs suffice for CNF clause counting?

A clause selects wires and rejects each negative row on which all selected wires are false. A family of negatives can share one clause accepting every positive exactly when its union omits some active wire of each positive. If some union covers a positive of width at most k, at most k negatives suffice to witness this: choose a negative covering each active wire. The Lean theorem shows that separation by m clauses is equivalent to coloring negatives with m colors while forbidding monochromatic obstructions of size at most k. The color of a negative names a rejecting clause. Conversely the clause for a color consists of the wires inactive on every negative of that color. The equivalence includes empty samples and zero clauses.

For the rank-2511 bank, every positive has width at most nine. Build the graph on all 468 negatives, with an edge exactly when the pair's union contains a positive. Enumerate all maximal cliques of its complement by Bron–Kerbosch and test their full unions against all positives. Every maximal clique passes, so on these banks every independent set can share a single clause. Ordinary graph coloring therefore suffices. A verified clique of incompatible negatives and a separating family of the same size establish the exact chromatic number and clause count.

| Fixed bank | Incompatible pairs | Maximal compatible groups | Largest group | Minimum clauses |
|---|---:|---:|---:|---:|
| Three OR grants, 46 wires | 108,787 | 222 | 8 | 221 |
| Append AND(19,32), 47 wires | 108,598 | 188 | 11 | 185 |

These two conclusions apply to monotone CNFs over the indicated fixed wires on the recorded samples. The Python replay checks the graph and cluster results, the packing, and all separating clauses. The general coloring equivalence has its own Lean statement and verification.

## Replay

Use the repository's pinned Lean 4.36.0 and CaDiCaL on PATH. From the archive root:

```sh
set -eo pipefail
p=research/results
python research/order3_case35_r459_obstructions.py
PYTHONPATH=research python -c 'import json; from order3_case35_twenty_or_continuations import classify; assert classify([459], seconds=150, first_rank=14) == json.load(open("research/results/case35-first14-r459-parent-238.json"))["jobs"][0]'
python research/order3_case35_twenty_or_continuations.py --parent "$p/case35-first14-frontier-237.json" --representatives "$p/case35-first14-reps-237.json" --root 459 --count 100 --seconds 150 --verify "$p/case35-first14-r459-fourths-238.json"
for level in parent fourths; do
  python research/order3_case35_r171_certify.py "$p/case35-first14-r459-$level-238.json" | cmp - "$p/case35-first14-r459-$level-proofs-238.jsonl"
done
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneBoundedClauseObstructions.lean research/statements/PlaneBoundedClauseObstructions.txt check
```

Both enumerations reproduced and eight regression tests passed. The checker, toolchain pin and definitions tree match upstream 2e53b7c9441d6b684f04545b09543b61ceabee87. The one-file fork branch is research/l-meta-2625-bounded-clause-obstructions.

Repository checker verdict for PlaneBoundedClauseObstructions against the archived auxiliary statement: ACCEPTED (check). The kernel rechecked 2,147 constants with Classical.choice, Quot.sound and propext. The submitted file SHA-256 was 624e45f284625b5ffeef88986e6ef922a34b90aab4d433f08c198e016609efdb. The manifest matched the submitted file and all 94 definitions files.
