# L-meta-2625 · Case 35 · First OR 1897

First grant 1897 is excluded in the fixed case. The frontier falls from 147 to 146 first representatives, starting with 1900. The unrestricted 63-gate existence question remains open.

The December 4 desk snapshot at 16:21 KST listed L-meta-2625 as a conjecture with three live reductions. Requesting this exact unit returned no lease (“not open”). The account had zero open upstream PRs. PRs #7762 and #8170 were both merged after acceptance and had no outstanding review request. The fork had 242 heads, including the prepared contributions and research parent `9722e3902bc0adb995cbbb441e0f5a422e9fd1d9`.

## Exhaustion of one first grant

Use the case-35 fixed 17-gate prefix, 19 physical guard reads, and a 46-gate suffix with 19 ORs, 17 guard-reading ANDs and 10 ordinary ANDs. All 52 positives and 468 negatives are used. Conjunctions and sharing are free in the relaxed OR search. The first OR grants w14 OR (w10 AND w20), where wire IDs start at zero. Each of the negative rows 198 and 200 initially requires 19 terms to cover the positives while staying false there.

The second OR leaves 17 ORs. Each negative pivot needing at least 18 terms forces all of those ORs to be false on it. The simultaneous clean cover for these pivots may therefore use at most 18 terms. Exact cover minima of 24 through 44 exclude 2,831 of 2,832 maximal second grants. There is an independently replayed packing for every one of these 2,831 choices; 18 shared certificates suffice. The final second rank 407 equals already excluded first rank 1584 on the 520 rows. The operands for 1897 are available before either grant. Exchanging the grants closes rank 407.

## One OR bound across two varying grants

Use the same original 43 wires, two grant inputs and negative pivots 158 and 165. The public Lean theorem gives an 18-OR lower bound for either of two pairs of envelope columns. A separating circuit may receive any pair of grant values on each row provided they are at most the envelope bits on positive rows and at least the envelope bits on negative rows. Monotonicity lifts the same circuit to the envelope inputs. Each pivot has an 18-positive packing. On the two pivots together, a 19-positive packing rules out a common cover of size 18 if only 17 ORs were used. The Lean file discharges all finite packing obligations for both envelope pairs.

One version lets the first grant vary below a specific positive envelope. The other freely allows both grants on positives when both grants are true at both pivots. The second grant may be arbitrary on all other negative rows. The reproducible Python count compares exact first and second grant columns with the Lean theorem's two envelope pairs and counts each compatible ordered pair once. Across 23 first ranks it finds 17,931 ordered pairs: 717 start with 1897 and 17,214 start with 22 other ranks. Those 22 ranks still have unexcluded second choices. The counts refer to ranked ordered pairs, not inequivalent complete circuits.

## Budget and replay

Exact cover DP used four workers, batches of 12 and no timeout. Each pivot packing search was capped at 20,000 nodes. After the exchange no projected or raw solver job remained; their configured budgets were 20 seconds per projected traversal and 120 seconds per raw replay. Timeout verdict is UNKNOWN. Pair coverage is an exact column comparison with no search timeout.

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1897-complete-192.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1897TwoGrantBound.lean research/statements/PlaneGrant1897TwoGrantBound.txt check
```

Full numerical replay reproduced 2,831 residual exclusions and one exchange. Three regression tests passed. Pinned Lean 4.36.0 and the repository checker returned **ACCEPTED (check)** for the two-grant theorem. The kernel re-checked 2,208 constants. Manifest hashes matched the submitted file and 94 definition modules at upstream commit `df72e4c0cb3ec76857b2db694751ebfebf48e19f`. The checked [single-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/df72e4c0cb3ec76857b2db694751ebfebf48e19f...seankim96:research/l-meta-2625-grant1897-two-grant-bound) points to fork commit `11b0fbb8e9fbd152c7463bb608e044802ebd1a05`. The theorem concludes a restricted lower bound, so it does not qualify as the exact desk unit or an official cut concluding that unit. No upstream PR or lease release was recorded.
