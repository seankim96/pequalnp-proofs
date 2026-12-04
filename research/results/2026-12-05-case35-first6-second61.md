# L-meta-2625 · Case 35, OR ranks (6,61)

The research parent is `de2c1961ee1537c27c9940349c215cebdc13bbc5`. The [project export](https://data.pequalnp.com/data/map/program/meta_complexity.4db66d7d07b9.json) generated 2026-12-04 23:29 UTC has status j (conjecture) for 2625. The targeted standard desk returned no lease. No outstanding author PRs; #7762 and #8170 are both merged.

## Scope and enumeration

Fix the 17-gate Case 35 prefix and 19 total guard reads. Allocate the suffix 20 OR gates, 17 guard-reading ANDs and nine ordinary ANDs. The first two OR operands may be guard-masked; after them arbitrary nonempty conjunctions and unrestricted fan-out are free. Local ranks index distinct truth columns on the ordered 52 positive and 468 negative inputs. All budgets below are wall time.

The first OR is OR(31,36), the second OR is OR(12,42). Their ranks are (6,61). Of 4,361 third choices, 15 passed the cover screen. Of their 67,790 fourth choices, just (61,2717,3931) and (61,3694,2789) remained. All 9,800 fifth choices were excluded. The same depth-by-depth replay covered the other seven second roots in the initial batch. All eight [61, 80, 82, 156, 162, 171, 174, 176] are computationally excluded in this relaxation.

| Pass | Nodes | Candidate edges | Retained edges | UNKNOWN |
| --- | ---: | ---: | ---: | ---: |
| thirds | 8 | 34567 | 41 | 0 |
| rest-thirds | 222 | 932763 | 2069 | 0 |
| fourths | 41 | 184148 | 2 | 0 |
| fifths | 2 | 9800 | 0 | 0 |


Each node had a 150-second limit. The independent raw-row replay reconstructs all menus in the first eight roots and checks their ordering digests and survivors via a separate cover implementation. The initial 300-second independent replay attempts timed out (UNKNOWN); a separate 1,200-second replay then finished and matched the saved results. Five additional second roots from the remaining 222 were recomputed with identical full records. Eight repository Case 35 regression tests passed. A separate 120-second cross-first probe obtained zero transfers of the original 230 second ranks using closed first ranks 5, 3 and 556 and one additional early OR.

## Formal result

In the (6,61) bank, any added Boolean column that allows a binary monotone tail with at most 17 ORs to accept all 52 positives and reject negative pivots 198 and 46 must be false at both pivots and true at two distinct members of each explicit 19-row positive packing. Otherwise the packing persists after the extension, requiring at least 18 OR gates. The negative indices are zero-based within the negative list. Greedy selection from 19-row packings (15,000 clique-search nodes per pivot, 180 seconds overall) retained 827 candidates at pivot 198 and 507 out of 4,361 after both tests. The 15 full-screen survivors satisfy the formal necessary condition.

Pinned Lean 4.36.0, upstream base `c7059098806ec5926ca7e4ba13d40c89e2b2a0f0`. `ACCEPTED (check): PEqualNP.Research.PlaneCase35First6Second61GrantHits; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2186 constants`. [One-file contribution](https://github.com/seankim96/pequalnp-proofs/commit/45acdfaf3686b7bfeee75de6ebf6b832013a75ac). The unrestricted 63-gate claim remains open.

## Resume

After assembly and signed substitutions, 210 second roots and 2032 paths remain at first rank 6. Resume at [180, 2642] in `case35-first6-final-209.json`. A surviving path is a pending search, not a circuit witness.

```sh
python research/order3_case35_first6_rank61_replay.py
python research/order3_case35_continuation_frontier.py research/results/case35-first6-seconds-208.json research/results/case35-first6-thirds-209.json research/results/case35-first6-rest-thirds-209.json research/results/case35-first6-fourths-209.json research/results/case35-first6-fifths-209.json | cmp - research/results/case35-first6-final-209.json
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35First6Second61GrantHits.lean research/statements/PlaneCase35First6Second61GrantHits.txt check
```

Within the 2,032 pending paths, 846 suffice as representatives. Each of the other 1,186 paths has a signed conjunction substitution audited on all 520 rows. The 180-second representative census completed. Those paths can be discarded only once their representative is closed. The ranked witnesses are in `case35-first6-representatives-209.json`.
