# Case 35, first OR 1870

On 4 December 2026 the 06:18 KST [project snapshot](https://data.pequalnp.com/data/lemma/L-meta-2625.20e5c8a55a15.json) listed L-meta-2625 as a conjecture. The fork had 231 branch heads. seankim96 had no open upstream PR, and #7762 and #8170 were merged with accepted checks and no actionable reviews. The predecessor was `850ed3d5994b9c18ea2b82ce6bc6fb015eca3ecf`. Last confirmed desk disposition was set aside. This session held no lease.

## Numerical exclusion

The 17-gate prefix has 43 available wires. In the 19-guard-read case the 46 remaining gates comprise 17 guard-reading ANDs, 10 ordinary ANDs and 19 ORs. Grant free conjunctions and arbitrary sharing on the 52 positives and 468 negatives. First choice 1870 is the OR of wires 13 and 21. After paying for this OR, the singleton cover maximum is 18 on 27 negatives, so a conjunction cannot finish the circuit. After paying for a second OR, 17 remain. The 3,047 maximal second choices split as follows.

| Exclusion | Choices | Evidence |
|---|---:|---|
| Exact simultaneous cover exceeds 18 terms | 3,038 | Minima 19 through 39. Each has a checked packing certificate. |
| Exchange with an excluded first choice | 5 | Second ranks 461, 462, 463, 481 and 596 equal excluded first ranks 1201, 1246, 1291, 1301 and 1255 on all tests, respectively. First OR 1870 uses only prefix operands and can be moved after the donor. |
| No continuation on projected tests | 4 | Rank 476 reached frontier sizes 2760, 0. Rank 682 reached 2587, 569, 0. Rank 684 reached 200, 0. Rank 781 reached 244, 222, 0. |

The branch is numerically excluded. The ledger leaves 157 first choices, starting at 1871. The unrestricted 63-gate question remains open.

## One checked obstruction for 865 choices

Of the 3,038 packing certificates, 2,928 use two pivots and 110 use three. Nine reusable certificates cover all these choices when tested separately. To certify families simultaneously, partition each certificate's ranks into batches. For a batch, give the extra input the union of its members' positive bits and the intersection of their negative bits. This relaxes every member for monotone circuits. A batch is retained only if the original packing still works on that single envelope. The ledger records 109 envelopes, their hexadecimal truth tables, donor certificates and disjoint rank lists. The auditor reconstructs each union and intersection and checks the full packing on the resulting 45-wire bank.

The largest batch contains 865 second choices and uses the certificate from rank 472 on negative rows 287 and 289. The Lean statement fixes all 52 positive masks and the two negative masks of that envelope. On each positive the last input may independently be any bit at most the envelope bit, and on each negative it may be any bit at least the envelope bit. If any fan-in-two monotone circuit separates the resulting rows, it has at least 18 OR gates. The proof lifts the positive evaluations and lowers the negative evaluations to the envelope by monotonicity, then applies the verified packing bound. Matching the 865 enumerated ranks to these masks is independently checked in Python. The theorem covers this family of suffixes.

A second compression test uses a virtual input true on all positives and exactly the certificate pivots among the negatives. Any candidate true on all those pivots is covered. Among 27 distinct donor pivot lists, seven such envelopes collectively exclude 1,742 choices, overlapping the main table. The two-pivot test on rows 282 and 291 alone covers 924. The audit checks each virtual input's packing and counts each candidate at most once.

## Budget and replay

Exact cover used four workers in batches of 12 with no deadline. Clique search allowed 20,000 nodes per query. Each projected search kept all 52 positives and the 48 negatives with highest singleton cover, ordered by row index in ties. Primary and replay allowed 20 seconds per rank, five workers, depth four and 850 MiB per worker. The first unfactorized traversal completed on all four ranks at 45 seconds per rank and two workers. A repeat at the same limit timed out on rank 682 and was recorded as UNKNOWN. The checkpoint specifies a 120-second limit per rank for the additional unfactorized audit. Only completed traversals can support an exclusion.

```sh
p=research/results/case35-grant1870-complete-181.json.gz
python research/order3_case35_grant1599_completion.py --checkpoint "$p" --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1870EnvelopeBound.lean research/statements/PlaneGrant1870EnvelopeBound.txt check
```

The complete replay with the 120-second raw limit passed, including rank 682, and all three regression tests passed. Pinned Lean 4.36.0 returned **ACCEPTED (check)** for PlaneGrant1870EnvelopeBound, rechecking 2,201 constants with propext, Quot.sound and Classical.choice. All 94 definition hashes matched upstream commit `eff8c9934f893a395394a1c20f70c599c0cbe369`. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/eff8c9934f893a395394a1c20f70c599c0cbe369...seankim96:research/l-meta-2625-grant1870-envelope-bound) contains the checked theorem at `61aa423218e9eea1de12de63c5092db575801870`. Its scope is a restricted family of suffixes of the desk problem.
