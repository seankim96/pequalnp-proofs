# L-meta-2625 · checkpoint 113 · OR of wires 3 and 36

The unrestricted 63-gate question is open. The starting research head was 045406da5adb6944e6239aff2d38b89b1d4ef729. The official state export of 2026-12-01T01:26:01.997Z lists node 2625 as conjectural. The desk paused intake and reported zero held steps for seankim96. No lease was acquired, renewed or released. The fork had 158 branch heads. The author's upstream open-PR search was empty. PRs #7762 and #8170 were merged after checker exit 0 and contain no actionable review changes. Upstream already contains R_meta_2625_50, R_meta_2625_317 and R_meta_2625_487.

## Conditional exclusion in case 35

Use the fixed physical prefix through OR(39,40), AND(7,41), AND(3,15), OR(12,42), then unguarded OR(3,36), as listed in the SAT command below. For the conditional packing census assume exactly 19 ANDs reading guard wire 32, ten ordinary ANDs and a budget of at most 19 suffix ORs. The authenticated input has 136 independent and 25 dependent sixth-AND products, with nine shared. This gives 152 distinct products, including 74 maximal representatives.

Four workers grouped up to four maximal products at a time and bisected failed groups. Integer replay over the 52 positive and 468 negative rows validated 23 grouped certificates, with 13 OR floors of 20 and ten of 21. These excluded 144 of 152 products. All eight remaining products were dependent, with a single maximal representative, 0x10011000. A further weighted packing certificate covers these eight and forces a floor of 20. Thus this conditioned third column has no surviving sixth-AND choice. The final census verifies its dependent and independent branches again against the cumulative rank archive.

## Why the last eight needed different evidence

In the last witness pool (preloads 0x200 and 0x10011000) two negative rows are compatible when their pair has a positive witness in the existing guarded test graph. A clique of **121** compatible rows is attained. A coloring partitions **all 468** negative rows into **121** classes, every pair within a class incompatible. A clique can pick at most one row per class. The lower and upper certificates therefore determine the exact maximum of 121 for this pool. The independent replay checks both certificates directly against the reconstructed graph, with no solver. They explain why a routine requiring 129 compatible rows cannot succeed here.

During discovery, the weighted MILP had a 12-second budget per model with one thread. Its three attempts requiring at least 129 rows reported infeasible (status 2); the shorter model reported optimal (status 0). The accepted integer witness uses 121 negative rows, total packing width 2072, a 91-row guard-off clique, 995 fixed-pair certificates, 125 additional fixed fibers and 45 blocked starting sources. With exceptional-port limit four, the trace contribution is 420. The resulting suffix-OR floor is ceil((2072+420)/121)−1 = 20.

We also computed the best packing width at each feasible short-mode size k = 97…121. There are 67 conflict components, the largest containing 27 vertices. The exact clique, coloring and width searches used no time or node cutoff. For each component a delete-or-include recurrence finds the maximum total row weight at every cardinality; convolution combines components. The row weights come from exact maximum flag packing in the existing pool. All 25 cardinalities give the same integer OR floor of 20 with the existing trace/port rule. The smallest admissible size already achieves it: at k=97, width 1695 and trace 280 give ceil(1975/97)−1 = 20. At k=97 the combined width and trace exceed 20k by 35, and at k=121 the surplus is 72. The optimized 97-row choice passes the original check_record with the inherited port certificates. As a separate upper check, take the k largest of the 121 class-wise maximum widths. This overestimates the optimum width by just four at every k=97…121 and gives a floor cap of 20 throughout. The packing optimization and coloring are reproducible finite computations. Their scope is this pool and rule.

## Lean attainment lemma

The previous checked lemma, PlaneMatchingTraceFourDeficit, gives universal lower bounds on total charged weight in the canonical eight-bit matching model. The new standalone theorem constructs size-k sets attaining the bounds. In the no-edge, no-exemption case, there are 93 words lighter than four with total cost 232 and 70 words at cost four. Taking the light words and any k−93 of the others realizes 4k−140 for every k from 93 through 163. In the one-edge case (bit 2 implies bit 0, its parent exempt), bit mask 250 charges six coordinates. There are 126 valid light words with total cost 288 and 45 further words costing four. The analogous choice realizes 4k−216 for every k from 126 through 171. The proof counts the light words and plateau in the Lean kernel, extracts a subset of the requested cardinality, and proves the card and sum formulas for the disjoint union. These are attainment witnesses for traces, with no claim that a circuit realizes the chosen words.

Pinned Lean 4.36.0 and the repository checker at upstream 22fce715c42a39fb9e635dbdc379ad62476a725d. The exact theorem statement is saved under research/statements/PlaneMatchingTraceFourAttainment.txt. The standalone one-file fork commit is 375efa4785aa5e312a1000a5519ab7b6005fa4f5. No matching posted desk statement or eligible official cut was assigned for this auxiliary theorem. The two direct CaDiCaL searches kept the physical prefix, allowed *at least* 19 guard reads and used separate 180-second and 120-second budgets. The second added the 146 packing-row seeds from grouped entry 6. Both timed out with zero decoded candidates. Their verdict is UNKNOWN.

## Verdicts and next checkpoint

```text
ACCEPTED (check): PEqualNP.Research.PlaneMatchingTraceFourAttainment; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2165 constants
PlaneMatchingTraceFourAttainment 95 verified source hashes
group size, passed: [((2, True), 1), ((4, False), 4), ((4, True), 14)]
group size, passed: [((2, False), 1), ((2, True), 7)]
group size, passed: [((1, False), 1), ((1, True), 1)]
floor histogram [(20, 13), (21, 10)]
independent, dependent, union, maximal 0 8 8 1 5a6c05f24cc1e9c82596bf3367d0956f936ebd75702ec93de5354348fb86d6ef
0x10011000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 152 24 23
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(3,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(3,36) with at least 19 ANDs reading wire 32: UNKNOWN, 202 encoded rows, 0 decoded candidates
packing clique / color upper bound 121 121
k / maximum width / color bound / trace / floor / floor cap 97 1695 1699 280 20 20
k / maximum width / color bound / trace / floor / floor cap 98 1711 1715 284 20 20
k / maximum width / color bound / trace / floor / floor cap 99 1727 1731 288 20 20
k / maximum width / color bound / trace / floor / floor cap 100 1743 1747 294 20 20
k / maximum width / color bound / trace / floor / floor cap 101 1759 1763 300 20 20
k / maximum width / color bound / trace / floor / floor cap 102 1775 1779 306 20 20
k / maximum width / color bound / trace / floor / floor cap 103 1791 1795 312 20 20
k / maximum width / color bound / trace / floor / floor cap 104 1807 1811 318 20 20
k / maximum width / color bound / trace / floor / floor cap 105 1823 1827 324 20 20
k / maximum width / color bound / trace / floor / floor cap 106 1839 1843 330 20 20
k / maximum width / color bound / trace / floor / floor cap 107 1855 1859 336 20 20
k / maximum width / color bound / trace / floor / floor cap 108 1871 1875 342 20 20
k / maximum width / color bound / trace / floor / floor cap 109 1887 1891 348 20 20
k / maximum width / color bound / trace / floor / floor cap 110 1903 1907 354 20 20
k / maximum width / color bound / trace / floor / floor cap 111 1919 1923 360 20 20
k / maximum width / color bound / trace / floor / floor cap 112 1935 1939 366 20 20
k / maximum width / color bound / trace / floor / floor cap 113 1951 1955 372 20 20
k / maximum width / color bound / trace / floor / floor cap 114 1967 1971 378 20 20
k / maximum width / color bound / trace / floor / floor cap 115 1982 1986 384 20 20
k / maximum width / color bound / trace / floor / floor cap 116 1997 2001 390 20 20
k / maximum width / color bound / trace / floor / floor cap 117 2012 2016 396 20 20
k / maximum width / color bound / trace / floor / floor cap 118 2027 2031 402 20 20
k / maximum width / color bound / trace / floor / floor cap 119 2042 2046 408 20 20
k / maximum width / color bound / trace / floor / floor cap 120 2057 2061 414 20 20
k / maximum width / color bound / trace / floor / floor cap 121 2072 2076 420 20 20
best replayed floor / least rows attaining it 20 97
fresh (3, 36, 0) 2646 331507 0 0 0
ranks / sha256 10716 828bda74ca178d2fb8f3beb7b403eddf7b7f517235815fbccb894cf28bde4dc8
covered / residual / maximal 1593 992 863
mask / distinct / distinct missing / layouts missing 0 969 814 817
mask / distinct / distinct missing / layouts missing 1 897 212 232
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (4, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332381 51 203 14 217 94 cff2ee35d8fc0b36d1134006e6dac5eb694f5442ece30a0e8bba98e201a115ac
survivors with marginal but no common-pool coverage 0
```

The final next-case line identifies the next raw column. Use its frontier digest and the cumulative ranks digest above at restart. SHA-256 below is over uncompressed JSON or JSONL bytes.

```text
10b67aeea2b58e739feb3dd9f6a05260dee126ff29877e19c447a1056bf33c4a  case35-h19-3-36-mask0-capacity-113.json
900f5041aa9bc7f541e8629ae59e73466a4e5091d20de08e59c1c8027114979b  case35-h19-3-36-mask0-grouped-113.jsonl.gz
c86ffebe53ec3b42bfaeacbbf63ff980c32a660bb9e71fc624ec60b3eb27246e  case35-h19-3-36-mask0-weighted-113.jsonl.gz
cff2ee35d8fc0b36d1134006e6dac5eb694f5442ece30a0e8bba98e201a115ac  case35-h19-4-36-mask0-postmask-frontier-113.json.gz
828bda74ca178d2fb8f3beb7b403eddf7b7f517235815fbccb894cf28bde4dc8  case35-h19-postmask-ranks-113.json.gz
```

## Reproduction

Run the following in the research checkout with CADICAL pointing at the pinned binary. Use the recorded upstream base and expected statement for the Lean check.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 3 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit113.txt --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 3 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --negative-seed 19 --negative-seed 33 --negative-seed 59 --negative-seed 161 --negative-seed 196 --negative-seed 262 --negative-seed 350 --negative-seed 366 --negative-seed 367 --negative-seed 370 --negative-seed 20 --negative-seed 34 --negative-seed 46 --negative-seed 198 --negative-seed 48 --negative-seed 62 --negative-seed 135 --negative-seed 192 --negative-seed 200 --negative-seed 213 --negative-seed 218 --negative-seed 224 --negative-seed 104 --negative-seed 260 --negative-seed 263 --negative-seed 275 --negative-seed 280 --negative-seed 296 --negative-seed 321 --negative-seed 325 --negative-seed 329 --negative-seed 330 --negative-seed 363 --negative-seed 377 --negative-seed 379 --negative-seed 402 --negative-seed 407 --negative-seed 427 --negative-seed 435 --negative-seed 7 --negative-seed 21 --negative-seed 22 --negative-seed 35 --negative-seed 37 --negative-seed 40 --negative-seed 49 --negative-seed 63 --negative-seed 64 --negative-seed 375 --negative-seed 42 --negative-seed 142 --negative-seed 143 --negative-seed 193 --negative-seed 28 --negative-seed 190 --negative-seed 195 --negative-seed 232 --negative-seed 239 --negative-seed 158 --negative-seed 243 --negative-seed 245 --negative-seed 287 --negative-seed 285 --negative-seed 344 --negative-seed 360 --negative-seed 352 --negative-seed 371 --negative-seed 445 --negative-seed 347 --negative-seed 451 --negative-seed 3 --negative-seed 16 --negative-seed 67 --negative-seed 44 --negative-seed 68 --negative-seed 83 --negative-seed 101 --negative-seed 102 --negative-seed 127 --negative-seed 156 --negative-seed 159 --negative-seed 162 --negative-seed 316 --negative-seed 163 --negative-seed 418 --negative-seed 166 --negative-seed 268 --negative-seed 171 --negative-seed 273 --negative-seed 303 --negative-seed 299 --negative-seed 378 --negative-seed 53 --negative-seed 413 --negative-seed 139 --negative-seed 410 --negative-seed 431 --negative-seed 5 --negative-seed 13 --negative-seed 41 --negative-seed 185 --negative-seed 51 --negative-seed 88 --negative-seed 99 --negative-seed 98 --negative-seed 221 --negative-seed 121 --negative-seed 133 --negative-seed 123 --negative-seed 138 --negative-seed 140 --negative-seed 146 --negative-seed 197 --negative-seed 282 --negative-seed 294 --negative-seed 103 --negative-seed 314 --negative-seed 306 --negative-seed 311 --negative-seed 439 --negative-seed 141 --negative-seed 374 --negative-seed 392 --negative-seed 74 --negative-seed 11 --negative-seed 24 --negative-seed 250 --negative-seed 248 --negative-seed 173 --negative-seed 8 --negative-seed 76 --negative-seed 95 --negative-seed 75 --negative-seed 78 --negative-seed 270 --negative-seed 257 --negative-seed 333 --negative-seed 442 --negative-seed 458 --negative-seed 281 --negative-seed 73 --negative-seed 118 --negative-seed 278 --negative-seed 298 --negative-seed 112 --negative-seed 226 --seconds 120 --witness /tmp/circuit113b.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-3-36-mask0-postmask-frontier-112.json.gz
h=bc519b03c8c814afdad8a92f69879839e2e19db13cc741ba4139f09b6cd8a8ae
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-3-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-113.jsonl.gz" --pair 3 36 --mask 0 >/tmp/disc113
python -u "$p" verify "$f" "$h" "$s-grouped-113.jsonl.gz" --pair 3 36 --mask 0 --output /tmp/left113.gz >/tmp/ver113
h=$(gzip -dc /tmp/left113.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left113.gz "$h" "$s-weighted-113.jsonl.gz" --pair 3 36 --mask 0 >/tmp/wgt113
python -u "$p" verify /tmp/left113.gz "$h" "$s-weighted-113.jsonl.gz" --pair 3 36 --mask 0 --output /tmp/last113.gz >/tmp/end113
if grep -q 'union, maximal 0 0 0 0' /tmp/end113; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-112.json.gz" "4578d5363fa10519729004b5e018ac7b3b5899fc19fe6177472bc50d5c008b63" 113 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --skip-empty --ledger "$s-grouped-113.jsonl.gz" --ledger "$s-weighted-113.jsonl.gz" >/tmp/all113
fi
python research/order3_case35_masked_certificate_cover.py "$f" bc519b03c8c814afdad8a92f69879839e2e19db13cc741ba4139f09b6cd8a8ae "$s-grouped-113.jsonl.gz" "$s-weighted-113.jsonl.gz" --case 3 36 0
p=research/results/case35-h19-3-36-mask0
OPENBLAS_NUM_THREADS=1 python research/order3_case35_packing_capacity.py "$p-weighted-113.jsonl.gz" 1 --replay "$p-capacity-113.json" --short-profile
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneMatchingTraceFourAttainment.lean research/statements/PlaneMatchingTraceFourAttainment.txt check
```
