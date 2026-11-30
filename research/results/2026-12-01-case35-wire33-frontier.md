# L-meta-2625 · checkpoint 106 · guarded wire 33

Resumed from fb778a6f2b3e0b85e4a7dcdecc553c6dc0c6b1c8 on December 1, 2026 KST. The public export at 2026-11-30T18:26:12.003Z listed the target as conjectural. The desk returned not_open / set_aside. No lease acquired or changed. Reviewed 150 fork refs and the author's open upstream PR list (empty). PRs #7762 and #8170 were both merged, with zero inline review comments.

## Exclusion for the fixed gate budgets

Case 35 third OR (19,33,1) computes wire 33 OR (wire 19 AND guard wire 32). Under exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 suffix ORs, the source frontier has 24 independent products and one dependent product, all distinct, with 22 maximal representatives. Integer certificate replay on the 52 positive and 468 negative rows excludes all 25. Seven grouped certificates give a suffix floor of 20 and three give 21. Every one of these ten certificates is necessary within this ledger. Zero survivors reached weighted discovery. Cumulative coverage is 1,577 of 2,585 distinct third columns. Resume with (19,37,1), with 40 independent candidates, zero dependent and 29 maximal. The next-frontier uncompressed SHA-256 is 60136beadcaa1e2924b03d19543fd3434470beb20aba255d4ac898e56b3fb35f.

Direct 63-gate synthesis kept the physical prefix ending AND(19,32), OR(33,45) and allowed at least 19 guard reads. CaDiCaL hit the 180-second time limit with 59 rows encoded and zero decoded candidates. Verdict UNKNOWN. The unrestricted existence question remains open.

## Size and structure of a minimum row suite

The 25 products, 46 donors and two output modes yield 2,300 comparisons, 1,604 distinct mismatch masks and 48 minimal masks under inclusion. The Python replay reconstructs the masks from the authenticated frontier and compares the complete minimal list with the Lean statement. The checker proves a minimum of 23 rows for that literal family. Twenty-one singleton masks force distinct rows. Two additional mutually disjoint masks avoid all those rows. A concrete 23-row hitting set matches that lower bound.

Numerical enumeration finds 261 optimal 23-row suites on the 24 independent targets. Adding the single dependent target removes 123 of those suites and leaves exactly 138. Each contains the 21 forced rows, positive row 44, and one of 138 negative rows. Independent targets alone also permit positive rows 24 and 25. The replay cross-checks all completions by intersecting the remaining requirements separately for each eligible positive row. Each of the five excluded extra positives misses two recorded masks whose negative parts are disjoint. These five two-mask certificates, together with one pure negative requirement, explain why row 44 is forced in an optimum. There is exactly one smallest subset of physical targets preserving *all* feasible suites: 22 targets, including the dependent one. Their indices and admissible-row mask are below. For a missing inclusion-minimal mask, its complement witnesses failure to preserve all suites.

A separate HiGHS binary hitting-set run (30 s per family, zero relative MIP gap) reached matching primal and dual objectives of 3 for the one dependent target, 23 for all independent targets, and 23 for their union. For the 0/1 mask-by-row incidence matrix M, minimize sum(x) subject to Mx ≥ 1. A separate binary packing run maximized sum(y) subject to Mᵀy ≤ 1 and produced 23 pairwise disjoint combined masks. The returned suites were also checked directly against every original mismatch mask.

## Proof and replay

Pinned Lean 4.36.0, upstream 3f1c5a00c26c087f049ce760181aa71639102069. The project checker judged the recorded finite statement, and all source hashes in its manifest were verified. Single-file fork commit c433261ff00364b5959b2ee90ff26f928e704a6e. This auxiliary result has no upstream PR because there is no open desk statement or eligible cut matching it.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35WireThirtyThreeProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2155 constants
group size, passed: [((2, True), 1), ((4, False), 3), ((4, True), 2)]
group size, passed: [((2, False), 1), ((2, True), 5)]
group size, passed: [((1, True), 2)]
floor histogram [(20, 7), (21, 3)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 25 10 10
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
independent targets / comparisons / distinct / minimal / minimum 24 2208 1537 45 23 [5, 7, 11, 12, 13, 15, 17, 18, 21, 22, 23, 24, 28, 30, 32, 34, 38, 39, 43, 49, 50, 51, 59]
dependent targets / comparisons / distinct / minimal / minimum 1 92 67 8 3 [16, 24, 71]
combined targets / comparisons / distinct / minimal / minimum 25 2300 1604 48 23 [5, 7, 11, 12, 13, 15, 17, 18, 21, 22, 23, 28, 30, 32, 34, 38, 39, 43, 44, 49, 50, 51, 92]
optimal pairs before / after dependent target 261 138
optimal pairs by number of negative rows [0, 138, 0]
excluded extra positive row / obstructing minimal-mask indices 24 28 29
excluded extra positive row / obstructing minimal-mask indices 25 28 30
excluded extra positive row / obstructing minimal-mask indices 26 22 23
excluded extra positive row / obstructing minimal-mask indices 29 22 23
excluded extra positive row / obstructing minimal-mask indices 45 22 23
independent completions per positive row [(24, 42), (25, 42), (44, 177)]
combined completions per candidate positive row [(24, 0), (25, 0), (26, 0), (29, 0), (44, 138), (45, 0)]
admissible negative rows for positive row 44, as a 520-bit mask 0x7dcbb1e0080005c000000e028000000365d1fdffc7ffd9e01ffce01f80002e000e4080000001c01fc7000000078fc0000001ff8020100000000000000000000000
minimum targets preserving every suite / number of cores 22 1
dependent target index / number of minimum cores retaining it 22 1
minimum target cores (zero-based, sorted by unsigned mask) [[0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]]
mandatory singletons / additional disjoint masks 21 0x300027000000 0xfdffb1e88f8005e800c00e1fb38000037fd1fdffc7ffd9fffffce01f83002ec00ee38f800001c01fc7c7c000078fdcf00001ff87e071e01f800000000000000000
ranks / sha256 10585 ccb558acf252409bc2672299a2fc8a6e0d97216bd472eb2f075a590af39c7a58
covered / residual / maximal 1577 1008 870
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 218 238
mask / distinct / distinct missing / layouts missing 2 669 167 206
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (19, 37, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2647 331383 0 40 0 40 29 60136beadcaa1e2924b03d19543fd3434470beb20aba255d4ac898e56b3fb35f
survivors with marginal but no common-pool coverage 0
```

Archive digests below use uncompressed bytes.

```text
f1e2c3e5e69d609837940de4670e80e584a38d86cd96e746ea5d206a3defb3b9  case35-h19-19-33-mask1-grouped-106.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-19-33-mask1-weighted-106.jsonl.gz
60136beadcaa1e2924b03d19543fd3434470beb20aba255d4ac898e56b3fb35f  case35-h19-19-37-mask1-postmask-frontier-106.json.gz
ccb558acf252409bc2672299a2fc8a6e0d97216bd472eb2f075a590af39c7a58  case35-h19-postmask-ranks-106.json.gz
```

Reproduction commands (CADICAL from the pinned toolchain). Use the upstream base above with the matching Lean file and expected statement for the last command.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 33 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-33-mask1-postmask-frontier-105.json.gz
h=cb22f6399cc50c60a87a91a8f42adabe6f8b1d56cfc32cc9cc2e48ada2a6fb45
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-33-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-106.jsonl.gz" --pair 19 33 --mask 1 >/tmp/disc106
python -u "$p" verify "$f" "$h" "$s-grouped-106.jsonl.gz" --pair 19 33 --mask 1 --output /tmp/left106.gz >/tmp/ver106
h=$(gzip -dc /tmp/left106.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left106.gz "$h" "$s-weighted-106.jsonl.gz" --pair 19 33 --mask 1 >/tmp/wgt106
python -u "$p" verify /tmp/left106.gz "$h" "$s-weighted-106.jsonl.gz" --pair 19 33 --mask 1 --output /tmp/last106.gz >/tmp/end106
if grep -q 'union, maximal 0 0 0 0' /tmp/end106; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-105.json.gz" "aa335352ef3ebc922cc82e3a2edd88d149c2f3fc67db42e5eca2e15627baea5a" 106 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --skip-empty --ledger "$s-grouped-106.jsonl.gz" --ledger "$s-weighted-106.jsonl.gz" >/tmp/all106
fi
python research/order3_case35_masked_certificate_cover.py "$f" cb22f6399cc50c60a87a91a8f42adabe6f8b1d56cfc32cc9cc2e48ada2a6fb45 "$s-grouped-106.jsonl.gz" "$s-weighted-106.jsonl.gz" --case 19 33 1
OPENBLAS_NUM_THREADS=1 timeout 240 python -u research/order3_case35_wire33_tests.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35WireThirtyThreeProfileMinimum.lean research/statements/PlaneCase35WireThirtyThreeProfileMinimum.txt check
```
