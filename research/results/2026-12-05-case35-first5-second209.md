# L-meta-2625 · Case 35, closure of first OR rank 5 and the rank-209 packing lemma

Resumed `e578fd431e08ff77c576c23755c419d7f17d3d40`. Project map generated 2026-12-04 22:21 UTC: unrestricted 63 gates still conjectural. The standard desk returned no lease for the requested assignment. Upstream PRs #7762 and #8170 are merged with no actionable changes; the author has no open upstream PRs.

## Exact restricted branch computation

The Case 35 prefix has 17 gates. There are 19 guard reads in total, and the suffix is allocated 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs. The first two OR operands may use a guard mask. After the second OR, arbitrary nonempty conjunctions and arbitrary fan-out are free. All column ranks are local to their parent and sorted on the 52 positive and 468 negative rows.

Fix OR(30,36), then OR(11,42), ranks (5,209). The existing third pass retained 15 of 4,445 possible third columns. Their 69,074 fourth choices left just (209,3141,4075) and (209,3833,3218). All 9,982 fifth choices were excluded. With 150 wall seconds per node there were no timeouts in these two passes. A separate replay reconstructed the 45-column bank from the raw input rows, rebuilt all third through fifth candidates and checked the surviving sets and choice digests. It completed within 240 seconds. **The fixed branch is computationally excluded.** The unrestricted lower bound stays open.

## Kernel-checked necessary condition on the third column

Let the input bank have the two fixed OR columns above and add any Boolean column g at bit 45. If a binary monotone tail with at most 17 OR gates accepts all 52 positives and rejects the two negative inputs indexed 48 and 377, then g must be false at both pivots and true on at least two distinct rows in each of two specific 19-row positive packings. All packing words and both pivot inputs are explicit in the theorem. If a packing had no pair of newly true bits escaping its pivot, all 19 rows would remain incompatible after adding g, forcing at least 18 residual ORs. This argument permits any auxiliary Boolean column, independently of its construction. In the enumerated OR-of-two-meets menu each surviving column hits exactly two rows of each packing, which the replay checks separately.

The two filters taken alone retain 866 and 790 candidates, and together retain 538 of 4,445. This is a necessary condition, with 15 left after the stronger full cover screen.

Pinned Lean 4.36.0, upstream base `e291a5b136d2346c769ed5b85ca2982c8fdc88ec`. Checker output: `ACCEPTED (check): PEqualNP.Research.PlaneCase35Rank209GrantHits; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2186 constants`. The proof file and all 94 definition module digests were checked. Eight Case 35 regression tests passed. [Standalone one-file contribution](https://github.com/seankim96/pequalnp-proofs/commit/39356381e5d7edb05ee41ad8fd6473ee441b46c1).

## Wider checkpoint

The previous frontier held 164 second roots and 2,041 pending paths. Of those paths, 859 are sufficient representatives; the 1,182 remaining paths each have a signed substitution into a representative. We checked all factor witnesses on all 520 rows. Conditional paths can be dropped only once their donor's continuation has been excluded. The frontier assembler enforces that dependency.

| Next OR | Attempted nodes | Candidate edges | Surviving edges | UNKNOWN |
| --- | ---: | ---: | ---: | ---: |
| 4 | 859 | 3,779,215 | 159 | 0 |
| 5 | 159 | 732,951 | 0 | 0 |

The table counts unique completed nodes and any timeout attempts. 25 identical replays were verified and counted once. A deliberate conflicting duplicate was rejected by the assembler. Each continuation had a 150-second wall limit; an expired budget leaves the original path open. The representative census had a 180-second process limit and completed. After assembling direct continuations, valid signed transfers and the discharged conditional paths, **0 second roots and 0 paths remain**. This exhausts all 2,512 second-OR choices under first rank 5, OR(30,36). An additional raw-choice and cover replay matched counts, ordering digests and survivor sets for one node from each of the 14 wider search batches. Sampled paths were [[783, 2907], [773, 3534], [783, 3596], [1659, 3520, 4438], [1680, 3609, 2514], [1649, 3672, 2659], [770, 2562], [770, 2853], [770, 3594], [770, 2570, 4012], [770, 2992, 3688], [770, 3612, 3075], [770, 3070], [770, 3525, 3075]]. The ledgers preserve the exact hashes and ranking at each stage.

A separate transfer probe for second rank 770 tried the 429 selected third representatives against previously closed first ranks 3 and 556. Of their 2,516 and 2,515 second columns, respectively, seven and five allowed both target first and second columns to be supplied with one more OR. None of those menus could also supply the required third column. This completed within a 240-second process limit and contributed zero exclusions.

Replay from the repository root:

```sh
python research/order3_case35_rank209_grant_hits.py
PYTHONPATH=research python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Rank209GrantHits.lean research/statements/PlaneCase35Rank209GrantHits.txt check
(cd research/results && python ../order3_case35_continuation_frontier.py case35-first5-final-207.json case35-first5-r209-fourth-208.json case35-first5-representative-fourths-208.json case35-first5-other-fourths-0-208.json case35-first5-other-fourths-1-208.json case35-first5-other-fourths-2-208.json case35-first5-r770-fourths-208.json case35-first5-r209-fifth-208.json case35-first5-representative-fifths-208.json case35-first5-other-fifths-0-208.json case35-first5-other-fifths-1-208.json case35-first5-other-fifths-2-208.json case35-first5-wide4-0-208.json case35-first5-wide4-1-208.json case35-first5-wide4-2-208.json case35-first5-wide4-3-208.json case35-first5-wide5-0-208.json case35-first5-wide5-1-208.json case35-first5-wide5-2-208.json case35-first5-wide5-3-208.json case35-first5-reps-208.json) | cmp - research/results/case35-first5-final-208.json
```

## Next first grant

The signed first-grant transfer closes first ranks 5 and 245 from the previous ledger. Of 2449 initial columns, 1131 remain open, represented by 962 first ranks. Two separately computed updates agreed on the entire resulting ledger. For the next representative, rank 6 = OR(31,36), the second-OR screen completed within its 120-second process limit. It retained 230 of 2,511 columns. Resume at first rank 6 and second rank 61 in `case35-first6-seconds-208.json`.

```sh
python research/order3_case35_completed_first.py research/results/case35-twenty-or-first-frontier-205.json research/results/case35-first5-final-208.json | cmp - research/results/case35-twenty-or-first-frontier-208.json
python research/order3_case35_first_rank_seconds.py 6 | cmp - research/results/case35-first6-seconds-208.json
```

The second-grant comparison for first rank 6, with a 120-second budget, identified 209 sufficient representatives. For each of the other 21 ranks the saved factors were checked on all 520 rows. Each exclusion depends on first closing its donor.

```sh
python research/order3_case35_second_representatives.py research/results/case35-first6-seconds-208.json | cmp - research/results/case35-first6-second-reps-208.json
```
