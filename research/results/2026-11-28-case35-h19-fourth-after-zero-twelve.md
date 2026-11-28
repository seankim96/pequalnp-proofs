# L-meta-2625, case 35, fourth OR after OR(0,12)

Start at fork a9d7b90d621db07076c3f838fb7376cbe4234f7d. Fix the 17 physical gates of case 35, total size 63, exactly 19 guard-wire reads, and a suffix of ten ordinary ANDs and nineteen ORs. Fix the first three ordinary gates to AND(3,15), OR(12,42), OR(0,12); the next two are arbitrary ORs. Test whether the sixth ordinary gate can be AND on the same 52 positive and 468 negative rows. The input frontier has 1,048 products, with 448 maximal representatives. Its decompressed SHA-256 is checked by the scripts.

## Classifying the fourth OR before adding new integer certificates

Enumerate all 2,712 distinct candidate truth columns for the fourth OR. For independent fourth and fifth ORs, test all 3,678,828 unordered pairs including equal operands; assign each surviving product to both possible fourth slots. For dependent ORs, explicitly include either the fourth wire or its mask as a fifth-gate operand. The 342,236 dependent pairs and 1,147 remaining triples agree with the parent census. The unions recomputed across all fourth columns reproduce exactly both parent sets (744 independent, 349 dependent).

| Fourth column outcome | Count |
|---|---:|
| No sixth-AND product remains | 2,439 |
| Can replace with a closed unmasked OR of older physical wires | 1 |
| Can replace with an unresolved unmasked OR of older physical wires | 26 |
| Still needs direct examination | 246 |

A donor has at least the original positive bits and at most its negative bits. Replacing the fourth gate in place preserves the number of ORs. Using two already-present physical wires needs no additional guard reads; existing masks can stay in the circuit. Monotonicity propagates the improvement through arbitrary shared AND/OR tails. The 26 reductions lead to unresolved representatives and do not count as impossibility results. The union across representative branches contains 1,046 products. The CSV includes the per-column counts, status, and an explicit operand pair for every substitution.

The closed substitution is OR(7,45) to OR(0,44). Both are true on exactly the same positive rows. The replacement removes 77 negative bits. In the fixed prefix, wire 45 is OR(0,12), wire 44 is OR(12,42), and wire 42 represents point 7 guarded by the OR of its four incident lines 17,19,20,24.

To reproduce the CSV and representative union, run from the fork checkout:

```sh
python research/order3_case35_h19_fourth_after_zero_twelve.py --csv /tmp/fourth.csv --frontier /tmp/fourth.json.gz
```

A separate direct search used the pinned Lean 4.36.0 CaDiCaL, the parent report's common arguments, third OR(0,12) and 60 seconds. It permitted at least 19 guard reads without the fixed ordinary split. Actual verdict: UNKNOWN at timeout, 56 encoded rows, zero decoded candidates. This outcome imposes no exclusion.

The public snapshot at 2026-11-28 12:28:31 UTC listed the unrestricted question as a conjecture. The desk issued no lease for this unit. PRs 7762 and 8170 were previously accepted and merged; there was no open PR on the account. Upstream at 34de3461120be7b40ae6d0934fd9ce4697ae02b0 retains the three existing reductions for L-meta-2625.
