# L-meta-2625 · checkpoint 96 · guarded wire 19 with raw wire 20

Continues 5af6bcddbff6a8ebb13febebfe591605be69ef84. The November 30 desk marked L-meta-2625 set_aside (not_open). The public export lists it as conjectural. No lease acquired or released. The two existing upstream PRs 7762 and 8170 were merged, with no actionable requests in their discussions. The checked lemmas below concern a restricted frontier. Their statements do not conclude the desk unit. The project accepts reductions only for eligible leases, so both files are on the fork.

## Restricted circuit exclusion

Case 35 with exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 suffix ORs. The third OR is wire 20 OR (wire 19 AND guard 32). Canonical operand order flips the mask to 1. The starting checkpoint has 97 independent and 11 dependent sixth ordinary AND products, 99 in their union with 45 maximal representatives, tested on 52 positive and 468 negative rows. Grouped search used four workers, starting with groups of four and splitting unsuccessful groups. It produced 20 certificates. On integer replay six imply an OR floor of 20 and fourteen imply 21. Their union excludes all 99 products under these constraints. The weighted stage had zero remaining candidates and made no optimization attempts. Independently, a fixed-prefix 63-gate CaDiCaL search with the full positive set, seeded negatives, operator bounds and at least 19 guard reads exhausted its 180-second budget on 59 encoded rows. Verdict UNKNOWN with zero decoded candidates. The unrestricted 63-gate lower bound remains open.

## Two exact finite lemmas

The pool theorem compares the literal 99 products and 20 pairs of preloaded columns, admitting either member of a pair raw or conjoined with the guard. A pool must supply both the fixed AND anchor and the product, preserving required positive bits and adding no forbidden negative bits. Lean verifies an explicit subcover of size 19 and a packing of 19 targets with pairwise-disjoint eligible pool sets. Any subcover must choose 19 distinct pools. The replay checks the source literals against the frontier, ranks and guard. Of the 20 pools only zero-based index 16 may be dropped. Exactly 97 products have a unique supplying pool. This minimum is relative to the recorded ledger.

The row theorem proves a hitting-set minimum of 34 on the 56 inclusion-minimal mismatch masks. The replay reconstructs those masks from 99 targets, 46 donor wires and two guard states (9,108 comparisons, 5,112 distinct mismatches). Thirty positive rows are forced and the residual profile problem needs four more rows. HiGHS used a 60-second limit and returned matching primal and dual bounds of 34. Integer counting by two methods gives 32 minimum suites, all with 33 positive rows and one negative row. Across the 17 guarded-wire branches, adding wire 20 gives four new minimal masks. All 32 earlier joint optima of size 55 satisfy them, so that joint minimum and its set of optima are preserved.

## Verification and next frontier

One-file branches against upstream 17021a58ffe39b97870dee74a37961814e05f6d0. The pinned Lean 4.36.0 checker accepted both expected statements, and their source hashes and all 87 definition-module hashes were verified. Scope of Lean verification is the two stated finite lemmas. The physical OR certificates and their assignment to the original frontier are replayed in Python.

- Pool minimum commit b9b301ada44aa73efeaf5776a3fb281fda92a033.
- Row minimum commit 6886b4290148b249fbe1fd6ccdb11f243f294f42.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35WireTwentyMinimumPools; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1718 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskTwentyProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
ranks / sha256 10364 baa1e38d193b7594c6f918f4a7afccd35c7070d5f00e542f65d4e55bbf56696f
covered / residual / maximal 1544 1041 881
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 229 249
mask / distinct / distinct missing / layouts missing 2 669 189 228
mask / distinct / distinct missing / layouts missing 3 531 24 40
double-masked maximal representatives 22
next / down-set (19, 21, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342337 11 111 11 111 67 d10e3e15d8b54f2eca67346a86653a663c813a41a267db15ffee2f664f2bf910
survivors with marginal but no common-pool coverage 0
```

## Replay

Run from the research checkout. Set CADICAL to cadical from the pinned toolchain. The discovery block rewrites its generated archives; use a fresh checkout to reproduce them.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 20 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-20-mask1-postmask-frontier-95.json.gz
h=0175df02edbec119fdf54c61e5b76f6b3d56a42e59a2a284e7d48c9454f07945
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-20-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-96.jsonl.gz" --pair 19 20 --mask 1 >/tmp/disc96
python -u "$p" verify "$f" "$h" "$s-grouped-96.jsonl.gz" --pair 19 20 --mask 1 --output /tmp/left96.gz >/tmp/ver96
h=$(gzip -dc /tmp/left96.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left96.gz "$h" "$s-weighted-96.jsonl.gz" --pair 19 20 --mask 1 >/tmp/wgt96
python -u "$p" verify /tmp/left96.gz "$h" "$s-weighted-96.jsonl.gz" --pair 19 20 --mask 1 --output /tmp/last96.gz >/tmp/end96
if grep -q 'union, maximal 0 0 0 0' /tmp/end96; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-95.json.gz" 77cfe561c07800e84103c9c4f3a4d33b10691870b2dcf8d6873eaf17a9bf9516 96 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --skip-empty --ledger "$s-grouped-96.jsonl.gz" --ledger "$s-weighted-96.jsonl.gz" >/tmp/all96
fi
python research/order3_case35_wire18_pool_literals.py --wire 20
python research/order3_case35_mask_three_profile_minimum.py --wire 20
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35WireTwentyMinimumPools.lean research/statements/PlaneCase35WireTwentyMinimumPools.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskTwentyProfileMinimum.lean research/statements/PlaneCase35MaskTwentyProfileMinimum.txt check
```

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(20,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
group size, passed: [((1, True), 1), ((4, False), 6), ((4, True), 5)]
group size, passed: [((2, False), 2), ((2, True), 10)]
group size, passed: [((1, True), 4)]
floor histogram [(20, 6), (21, 14)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
zero-based individually dispensable pool indices [16]
products / necessary pools / minimum replayed OR floor 99 19 20
products served by just one pool 97
targets / wires / comparisons / distinct / minimal 99 46 9108 5112 56
minimum and selected row indices 34 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 19, 20, 21, 22, 23, 24, 28, 32, 33, 34, 35, 36, 37, 38, 39, 43, 48, 49, 50, 51, 86]
forced positives / minimum for pure positive and pure negative clauses 30 32 1
positives / negatives / extendible positive sets / suites 32 2 0 0
positives / negatives / extendible positive sets / suites 33 1 3 32
branches / physical comparisons / distinct mismatches / previous and current minima masks 17 310224 166653 113 117
added / lost minimal masks 4 0
previous and surviving optimum suites 32 32
```
