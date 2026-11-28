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

## Integer-certificate closure for OR(0,12)

All 448 maximal representatives yielded certificates. Discovery used four workers, greedy negative-row and guard-off cliques, and an exact maximum independent set of positive flags per selected negative row, with memoized branching and no per-packing timeout. Each result was independently replayed with the pre-existing integer witness checker. The required OR count was at least 20 in 47 certificates and at least 21 in 401 certificates. Both values exceed the 19 available ORs. Signed dominance supplies all 1,048 original products from these pools. Replaying the fourth-OR census leaves zero independent or dependent products across all 2,712 fourth columns. This excludes a sixth ordinary AND in the stated configuration.

```sh
OPENBLAS_NUM_THREADS=1 python research/order3_case35_h19_zero_twelve_certificates.py verify research/results/case35-h19-0-12-integer-50.jsonl.gz
OPENBLAS_NUM_THREADS=1 python research/order3_case35_h19_raw_frontier_index.py --write-next-to /tmp
```

The baseline archive expands to the 42 raw pair frontiers marked open in the run-48 CSV. The expanded bytes of each row are checked against that row's pre-existing SHA-256. The second command replays 1,031 certificates added after that census and the 448 current certificates before updating all 78 pair statuses.

## Monotone port pruning in Lean

For a monotone circuit computing a positive DNF, input ports may independently erase true inputs while preserving every port belonging to any satisfied term. The circuit still computes the original DNF for every assignment. For an accepted input, pick a satisfied term and evaluate the original circuit at exactly that term. Its port values are bounded by the pruned values. Conversely the pruned values are bounded by the original input on every port. These two applications of monotonicity prove the equivalence.

For the incidence DNF, a selected occurrence of point 7 can use the available wire computing point 7 AND the disjunction of its incident lines. On any satisfied term containing point 7 its incident line is true. Other ports may continue to use the original point. This argument applies on all inputs. A gate-cost claim requires the guarded wire to be available, as it is in the fixed prefix.

The pinned Lean 4.36.0 project checker returned `ACCEPTED (check)`, with 1,715 kernel-rechecked constants and an empty axiom list. The theorem source SHA-256 is `4fccb2423c4fe3dd420cd3bd330586ff05cc498a58eb31c409bdc93ec3dd8763`. All 87 definition digests matched the committed upstream sources. A separate import typechecked the exact signature and reported no axiom dependencies. The one-file fork head is `45dd2bb7ec0b7fc8ce04f606708336471c33582f`, based on upstream `34de3461120be7b40ae6d0934fd9ce4697ae02b0`. The desk issued no lease and the proof is available for comparison on the fork. It establishes the pruning rule. The unrestricted 63-gate question was still a conjecture at the 12:42:58 UTC project snapshot.

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneIncidencePortPruning.lean research/statements/PlaneIncidencePortPruning.txt check
```

## Next raw pair

The cumulative census resolves 39 of 78 raw point pairs. Earlier-wire donors and resolved raw pairs account for 1,247 of the 2,585 third-OR columns. The smallest remaining raw pair is OR(8,12), with 897 independent and 226 dependent products. Their union contains 1,058 products and has 418 maximal representatives. Full enumeration (3,703,281 independent pairs and 344,150 dependent pairs) agreed byte-for-byte with refiltering the archived row. The uncompressed frontier SHA-256 is `8aa52d6f5b927cea849a57934f043a4dd8dcaed3b98dbfdfcb80b275a4871264`.

A separate direct CaDiCaL run fixing OR(8,12) allowed at least 19 guard reads and used 45 seconds. Actual verdict was UNKNOWN at timeout, with 56 encoded rows and zero decoded candidates. Neither direct run supplies a lower bound.

Reproduce either direct run from the fork checkout, substituting the third OR and wall-clock limit for the final two arguments as indicated above. CADICAL is the executable included in the pinned leanprover/lean4:v4.36.0 distribution.

```sh
python research/order3_prefix_search.py --solver "$CADICAL" --case 35 \
  --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 \
  --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 \
  --all-positives --negative-seed 1 --negative-seed 2 --operator-bounds \
  --shared-guard-budget --min-guard-reads 19 --eleventh AND 0 17 --wire-credit \
  --twelfth AND 0 23 --adaptive-charge --thirteenth AND 0 25 --trace-budget \
  --preloaded-trace --guard-read-ceiling --or-trace-density --fourteenth OR 17 19 \
  --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 \
  --star-probes --after-fifteen AND 3 15 --after-fifteen OR 12 42 \
  --after-fifteen OR 8 12 --seconds 45
```

## OR(8,12) with a fourth OR attaching another point

For each point t other than 8 or 12, fix the fourth ordinary gate to OR(OR(8,12),t). Allow all fifth ORs and both masked and unmasked sixth-AND operands. Intersect their candidate truth columns with the digest-checked full raw-pair frontier. The eleven restricted unions have 270 different products in total and 155 maximal representatives. The per-point CSV gives the number of fifth columns and nonempty columns before these new certificates.

The first pass generated 154 independently replayed integer certificates (75 with OR floor 20 and 79 with floor 21). Ten of the eleven attachments closed. For t=3, one fifth OR and one product remained. Across the full OR(8,12) branch these certificates reduce the 1,058 products to 728, with 288 maximal representatives. The independent and dependent components have 631 and 162 products. Separate enumeration of all eleven fourth attachments and of the entire raw pair reproduced these results. The 728-product archive has uncompressed SHA-256 `6b309ff443b0e92ca97541e8e09a712041767306cd14211fbc6982fe6f79843a`.

```sh
OPENBLAS_NUM_THREADS=1 python research/order3_case35_h19_eight_twelve_attachments.py --verify research/results/case35-h19-8-12-attachment-witnesses-50.jsonl.gz
```

## Closing the entire OR(8,12) branch

A second pass produced 282 additional checked certificates (86 at OR floor 20, 196 at 21). Up to 24 deterministic reorderings of the negative rows per remaining maximal target provided two more floor-20 witnesses. Four products remained, one independent and three dependent. Their intermediate archive has uncompressed SHA-256 `f9f75fa6e1a0a2cf7101951de3163eeb6674e3ca441b08a62d67b25e38861cf3`.

For those four products, use a binary variable for each negative row. Forbid choosing both ends of any pair lacking a positive witness. The objective weights each chosen row by its exact positive packing size plus a constant. HiGHS had a 12-second limit per objective, one thread per optimization. Seek at least 129 rows with offsets −8, 0 and 4; if needed, use 97–128 rows with offsets −14, −10, −8 and 0. Only candidates accepted by the separate integer checker enter the final ledger. An infeasible 129-row packing or a timed-out optimization by itself excludes no circuit.

Two ordinary witnesses on 135 and 133 rows gave floor 20. The other two used 123 and 128 rows. Their compatibility certificates include 1,019 and 1,021 fixed-port pairs, respectively, plus 16 and 17 higher-order fixed-port sets. These rule out five exceptional ports by exhausting receiver partitions. Both separately checked floors are 20. Taken together the 442 certificates (167 at floor 20 and 275 at floor 21) cover all 1,058 products. Fresh enumeration of all 3,703,281 independent pairs and 344,150 dependent pairs leaves zero. This also closes the remaining point-3 attachment from the preceding section.

The raw-pair census now resolves **40 of 78**. Earlier-wire donors and these raw-pair substitutions cover **1,248 of 2,585** third-OR columns under the fixed sixth-AND question. The next smallest raw pair is **OR(3,12)**. Its 873 independent and 260 dependent candidates have a union of **1,059**, with **372 maximal representatives**. The new frontier was independently enumerated over 3,684,255 independent pairs and 342,702 dependent pairs. Both methods returned identical bytes with SHA-256 `63fa112288b182c213dea21c65031ffb6b1d761260ab1a3df01bc44a786dc7eb`. Resume from `case35-h19-3-12-post-eight-twelve-50.json.gz`.

The direct CaDiCaL run for OR(3,12) (same command above with operands 3 and 12, 45 seconds) returned UNKNOWN at timeout, 56 encoded rows and no decoded candidates. The public project still listed the unrestricted task as a conjecture at 12:55 UTC.

Replay both OR(8,12) groups, the supplemental and final witnesses, and then the cumulative census:

```sh
OPENBLAS_NUM_THREADS=1 python research/order3_case35_h19_third_eight_twelve.py verify
OPENBLAS_NUM_THREADS=1 python research/order3_case35_h19_raw_frontier_index.py --include-eight-twelve --write-next-to /tmp
```

To repeat discovery on the final four products, pass the intermediate archive and a new output path:

```sh
OPENBLAS_NUM_THREADS=1 python research/order3_case35_h19_weighted_floor.py research/results/case35-h19-8-12-post-eight-twelve-50.json.gz /tmp/last-four.json.gz
```

The census reuses the authenticated run-48 baseline. Every previously open raw row was recovered with its original byte digest, then filtered only by new integer-checked ranks. As an additional cross-check, generating the two closing pairs and the next pair from the older candidate pool keys gave the same bytes as the authenticated-frontier method.
