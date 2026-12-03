# Case 35, first-OR grant 1479

L-meta-2625. Parent fork checkpoint 8fb8808141be4be38f8ae267071c1acc2be1f492 had 204 unresolved first-OR representatives. The [December 3 project map](https://data.pequalnp.com/data/map/overview.b1681e3d412f.json) still lists the unrestricted problem as conjectural. The desk reported set_aside. No lease was acquired, renewed, or released. Reviewed the 216 fork heads and the account's open upstream PRs. Both #7762 and #8170 were merged, with no inline review threads.

## A concrete certificate

Fix first-OR grant 1479 and, next, the OR of bank wires 26 and 41 (zero-based). This second OR is rank 0 in the deterministic signed-dominance ordering. There are now 45 bank wires. The new Lean theorem states that at least 19 conjunctions are required to cover 19 specified positive inputs if every conjunction must be false on four specified negative inputs. Both sides of the finite instance are written as masks on the 45 wires. The Python reconstruction checks the masks against the project input ordering. The checker judges the theorem about those literal masks.

The four negative rows have indices 46, 48, 299 and 306. For every pair of the 19 positive rows, one of these negatives contains all wires that are true on both positives. A conjunction covering the pair would therefore also accept that negative. Assigning each positive to a conjunction covering it gives an injection into the collection of conjunctions. This argument permits arbitrary factor lists and reuse.

To apply the certificate in the search, the case fixes 17 prefix gates, 43 prefix wires and 19 guard reads. The 46-gate suffix has 17 guard-reading ANDs, 10 other ANDs and 19 ORs. The relaxation grants the first suffix OR and permits unlimited conjunctions and fan-out. After the next OR there are 17 ORs left. On each of the four negatives, a separate packing of 18 positive flags has at most one flag per pivot-false starting wire. A false conjunction can be replaced on that pivot by any false factor. A pivot-false OR can reduce the required number of terms by at most one; a pivot-true OR cannot reduce it. Thus every one of the remaining 17 ORs would have to be false on all four pivots. Pulling back a single output term across these ORs can give at most 18 pivot-clean initial terms, contradicting the 19-term bound. The [previously checked pullback lemma](https://github.com/seankim96/pequalnp-proofs/blob/a1fd5cbfc28446c9fb079fe8ccbb1f5a9321f63a/lean/PEqualNP/Research/PlaneSimultaneousPivotCover.lean) handles fan-out explicitly.

## Coverage within 1479

There are 2,905 maximal second-OR representatives under this first grant. Of these, 1,832 satisfy the four tight-row tests and all 171 pair conditions using the same 19 positives. The script cross-checks the list by rebuilding single-row covers over the augmented bank and by updating pair witnesses one wire at a time. Within these 1,832, a fixed set of four 18-flag packings works for 1,294 representatives. An adaptive search with a budget of 250 recursive calls per row/support key finds explicit packings for 1,804 representatives in all. Each returned packing is checked directly against the bank. The other 28 are still certified by exact single-row cover calculations in the numerical replay. In 208 cases the reference last wire also dominates the candidate on all 23 projected rows. These overlapping counts describe second ORs under 1479; they are not additional first-OR exclusions.

The full 1479 traversal on all 52 positive and 468 negative inputs gave 2,905, 10,303, 185, and zero successor banks in both implementations. That numerical traversal covers all second representatives, including the ones outside the four-pivot certificate. It does not settle the unrestricted circuit question.

## Reproduction

From the fork root, run `python research/order3_case35_grant1479_packing.py` for the packing replay. The exact set-cover routines have no time cutoff in this replay. The archive case35-grant1479-packing-168.json.gz includes the hashed grant archive, second-rank ordering hash, operands, selected rows and masks, packings, covered ranks, and each attempted first-OR verdict.

Run `python research/order3_case35_first_or_batch.py research/results/case35-residual-factors-167.json.gz --joint --depth 6` with either of the following parameter sets. Seconds are per primary or independent replay per grant.

| Offset | Limit | Seconds | Workers |
|---:|---:|---:|---:|
| 0 | 5 | 360 | 2 |
| 5 | 35 | 85 | 3 |

A first representative is credited only after both searches empty with identical level counts. Timeouts are UNKNOWN. Unattempted previously unresolved indices stay in the ledger.

The pinned Lean 4.36.0 checker returned **ACCEPTED (check)** for PEqualNP.Research.PlaneCase35Grant1479Packing. The kernel rechecked 2,151 constants using propext, Quot.sound and Classical.choice. The research source hash matches the fork file and all 94 definition hashes match upstream d532357320a68d63fbc84f6c4e7bbda809626bda. The checker invocation is `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Grant1479Packing.lean research/statements/PlaneCase35Grant1479Packing.txt check`. [Single-file upstream comparison](https://github.com/open-goat/pequalnp-proofs/compare/d532357320a68d63fbc84f6c4e7bbda809626bda...seankim96:research/l-meta-2625-grant1479-packing), fork commit c695004d48141d8a75159d70c58026eeab5911bc. No desk PR was submitted.

## Exact minimum on the four-pivot projection

The stronger one-file statement PlaneCase35Grant1479ExactCover uses all 52 positive masks for OR(26,41) and the same four negative masks. It includes a packing of 30 flags, checks all 435 pair obstructions, and gives an explicit list of 30 conjunctions covering the 52 flags while rejecting the four pivots. These are matching lower and upper bounds for the number of conjunctions on that projection. A 63-gate continuation would require at most 18 such conjunctions. The 30-term cover by itself makes no claim about the other 464 negative rows or the gate cost to implement its terms.

The 30 packed flags yield a numerical certificate for further choices of the second OR. Keep every packed flag on which the proposed new wire is false, plus at most one on which it is true. Each retained pair inherits a witness from the 44-wire bank since the new wire cannot be true on both flags. Whenever this yields 19 flags, the script checks all 171 pair witnesses on the actual enlarged bank again. Exactly 2,007 of the 2,905 representatives keep all four pivots tight; 2,002 admit this thinned packing. The thinned packing together with the original 19-flag test covers all 2,007. This explains the exclusion of these second-OR choices within first grant 1479.

## First-OR frontier

27 of 40 attempted first-OR representatives were excluded on matching primary and independent traversals. All five 360-second runs closed. The 85-second batch had 22 exclusions and 13 UNKNOWN timeouts. The 164 previously unresolved representatives outside the batch were not attempted. No extra first-OR grant transferred from an excluded concrete donor. There are now 177 remaining out of 2,905; next index 1584. The unrestricted 63-gate question remains open.

The exact-cover theorem independently returned **ACCEPTED (check)** under the pinned checker. The kernel rechecked 2,153 constants with the same three axioms. Verified the one research hash against the fork and all 94 definition hashes against the same upstream base. Replay with `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Grant1479ExactCover.lean research/statements/PlaneCase35Grant1479ExactCover.txt check`. [One-file exact-cover comparison](https://github.com/open-goat/pequalnp-proofs/compare/d532357320a68d63fbc84f6c4e7bbda809626bda...seankim96:research/l-meta-2625-grant1479-exact-cover), fork commit 610e002ba998da6b812eccacf0cf6149c5288bc2.
