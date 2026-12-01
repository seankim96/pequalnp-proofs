# L-meta-2625 · checkpoint 112 · OR of wires 2 and 43

Start from fb84ae0283c8ff03e17f992710af666e7f7c0187. The project export of 2026-12-01T00:22:14.673Z listed L-meta-2625 as conjectural. The desk paused new assignments and reported zero held by seankim96. No lease was acquired. The fork had 157 branch heads. The author had no open upstream PRs. PRs #7762 and #8170 were merged with accepted checks and no outstanding changes.

## Sixth-AND exclusion under the fixed third OR

Fix case 35 through OR(39,40), AND(7,41), AND(3,15), OR(12,42), followed by unguarded OR(2,43). Assume exactly 19 ANDs reading guard wire 32, ten ordinary ANDs and at most 19 suffix ORs. The input has 149 independent and 21 dependent sixth-AND products. Seventeen are shared, yielding 153 distinct products and 64 maximal representatives. The digest of the uncompressed input is fd1c1bd2500b389309bc3478ea56ca145267c6d57f2142b0b4c611eec1dfb3c8.

The four-worker integer packing search grouped four maximal products at a time, then bisected failed groups. All 153 products are covered by 26 certificates checked on 52 positive and 468 negative rows. Seventeen give a floor of 20 suffix ORs and nine give 21. No survivor needed the weighted MILP fallback. The integer replay also computed a minimum subcover of these 26 certificates. The final census below rechecks this third column with zero survivors.

Two direct 63-gate SAT searches retained the physical prefix and allowed at least 19 guard reads. The first ran for 180 seconds with all positives and five specified negative seeds. The second ran for 120 seconds and also seeded the 143 negative packing rows from one-based ledger entry 25 (floor 21). Both returned UNKNOWN. The unrestricted 63-gate question remains open.

## A reusable Lean bound for the root-weight calculation

The replay assigns distinct eight-bit trace words to k rows. When each physical paid output is selected at most once, its matching-weight subroutine considers up to two disjoint implications between bit positions, in canonical order 2 implies 0 and 3 implies 1. An implication excludes the bit pattern where the child is 1 and its parent is 0. Charge one for each set root bit (all bit positions other than these children), optionally exempting a single root.

For any injection into the permitted words, the theorem proves that the sum of charged bits is at least **4k − 140** with all roots charged, and at least **4k − 216** with one root exempt. The Lean statement uses addition to avoid truncated subtraction. The exempt index is allowed to name any bit, with 8 designating no exemption. For each word of weight w, charge its deficit max(0, 4 − w). Injectivity bounds the total deficit by its sum over the full permitted domain. The kernel checks this sum against the claimed cap for all three edge counts and all nine exemption choices. The statement assumes the matching model and distinct words. The circuit-to-trace and packing premises are supplied by the existing replay.

The bounds are sharp at every row count used in this branch. With no edges and no exemption there are 93 words below weight four, with total weight 232, and 70 further words at weight four. Selecting the light words and any k−93 of the weight-four words attains 4k − 140 through k=163 in the search range. With one edge and its parent exempt, 126 light words have total weight 288 and 45 further words have weight four. This attains 4k − 216 through k=171. The upper-bound witnesses and sharpness ranges were checked by integer enumeration. The Lean theorem is the universal lower bound.

A separate polynomial calculation checks the full k=129…256 optimization. Each charged implication pair contributes 1+2x, or 3 when its root is exempt. A charged free bit contributes 1+x and an exempt free bit contributes 2. Multiplying the factors gives the weight histogram. It agrees with all enumerated domains and exemptions. With all roots charged the edge-free model minimizes the sum throughout. With one exemption the one-edge model with exempt parent wins up to 182, ties the edge-free model at 183, then the edge-free model wins. These higher-k comparisons are integer results.

The 26 circuit certificates used k=134…158. Replacing only the matching-weight routine with the affine bounds and regenerating the remaining clique, packing and exception checks gave exactly the same 26 floors and excluded all 153 products. For example, ledger entry 25 uses k=143 and packing width 2342. Its two trace contributions total at least 712, giving ceil((2342+712)/143)−1 = 21 suffix ORs. Across 84 nonempty grouped ledgers through checkpoint 112, all 8,121 simple certificate records used k=129…158. The archive scan verified that the old and new root-weight values agree at every observed k under both exemption modes. Only the 26 current circuit certificates were replayed in full using the substitution.

## Checker, budget and restart

Pinned Lean 4.36.0, upstream 8f54d7dadacf2dfa992beec94393a44b25c16010, one-file fork commit ec884a8abc466ff7185709ae9394b3155163f2d7. There was no matching posted desk unit or eligible cut for this auxiliary theorem. The unrestricted lower bound has no new proof or upstream PR.

```text
ACCEPTED (check): PEqualNP.Research.PlaneMatchingTraceFourDeficit; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2170 constants
PlaneMatchingTraceFourDeficit 95 verified source hashes
group size, passed: [((4, False), 7), ((4, True), 9)]
group size, passed: [((2, False), 3), ((2, True), 11)]
group size, passed: [((1, True), 6)]
floor histogram [(20, 17), (21, 9)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 153 26 25
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(2,43) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(2,43) with at least 19 ANDs reading wire 32: UNKNOWN, 199 encoded rows, 0 decoded candidates
exempt / first k / last k / optimum (edges, exempt paired root) False 129 256 ((0, 0),)
exempt / first k / last k / optimum (edges, exempt paired root) True 129 182 ((1, 1),)
exempt / first k / last k / optimum (edges, exempt paired root) True 183 183 ((0, 0), (1, 1))
exempt / first k / last k / optimum (edges, exempt paired root) True 184 256 ((0, 0),)
one root exempt False exact interval 129 163
one root exempt True exact interval 129 171
matching edges / mask / light count / light weight / weight-four count 0 255 93 232 70
matching edges / mask / light count / light weight / weight-four count 1 250 126 288 45
nonempty archived ledgers / records / range 84 8121 129 158
replayed floors [(20, 17), (21, 9)] word counts 134 158
products covered at floor 21: independent / dependent / union 25 0 25
distinct candidates covered 153
ranks / sha256 10692 4578d5363fa10519729004b5e018ac7b3b5899fc19fe6177472bc50d5c008b63
covered / residual / maximal 1591 994 864
mask / distinct / distinct missing / layouts missing 0 969 816 819
mask / distinct / distinct missing / layouts missing 1 897 212 232
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (3, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2646 331507 69 136 25 152 74 bc519b03c8c814afdad8a92f69879839e2e19db13cc741ba4139f09b6cd8a8ae
survivors with marginal but no common-pool coverage 0
```

Resume at the final next-case line above, using the listed archive digest and candidate counts. Archive SHA-256 values cover uncompressed bytes.

```text
0e0189af93f7c470224df99e196acfd6310058e35c38dfed087f9f6c2550df13  case35-h19-2-43-mask0-grouped-112.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-2-43-mask0-weighted-112.jsonl.gz
bc519b03c8c814afdad8a92f69879839e2e19db13cc741ba4139f09b6cd8a8ae  case35-h19-3-36-mask0-postmask-frontier-112.json.gz
4578d5363fa10519729004b5e018ac7b3b5899fc19fe6177472bc50d5c008b63  case35-h19-postmask-ranks-112.json.gz
```

Reproduce from the research checkout with CADICAL set to the pinned binary. Use the upstream base with the matching statement for the final checker.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 2 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit112.txt --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 2 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --negative-seed 19 --negative-seed 20 --negative-seed 21 --negative-seed 25 --negative-seed 33 --negative-seed 59 --negative-seed 161 --negative-seed 176 --negative-seed 187 --negative-seed 196 --negative-seed 262 --negative-seed 321 --negative-seed 350 --negative-seed 360 --negative-seed 363 --negative-seed 366 --negative-seed 367 --negative-seed 370 --negative-seed 375 --negative-seed 46 --negative-seed 198 --negative-seed 48 --negative-seed 377 --negative-seed 62 --negative-seed 63 --negative-seed 135 --negative-seed 192 --negative-seed 200 --negative-seed 379 --negative-seed 213 --negative-seed 224 --negative-seed 101 --negative-seed 104 --negative-seed 260 --negative-seed 263 --negative-seed 280 --negative-seed 325 --negative-seed 329 --negative-seed 275 --negative-seed 413 --negative-seed 142 --negative-seed 1 --negative-seed 3 --negative-seed 4 --negative-seed 7 --negative-seed 9 --negative-seed 15 --negative-seed 40 --negative-seed 49 --negative-seed 166 --negative-seed 167 --negative-seed 195 --negative-seed 232 --negative-seed 239 --negative-seed 158 --negative-seed 243 --negative-seed 245 --negative-seed 250 --negative-seed 287 --negative-seed 285 --negative-seed 303 --negative-seed 320 --negative-seed 344 --negative-seed 348 --negative-seed 352 --negative-seed 371 --negative-seed 441 --negative-seed 445 --negative-seed 347 --negative-seed 2 --negative-seed 173 --negative-seed 64 --negative-seed 42 --negative-seed 68 --negative-seed 51 --negative-seed 83 --negative-seed 127 --negative-seed 143 --negative-seed 156 --negative-seed 159 --negative-seed 153 --negative-seed 193 --negative-seed 5 --negative-seed 268 --negative-seed 171 --negative-seed 314 --negative-seed 234 --negative-seed 328 --negative-seed 278 --negative-seed 378 --negative-seed 53 --negative-seed 419 --negative-seed 456 --negative-seed 432 --negative-seed 454 --negative-seed 333 --negative-seed 272 --negative-seed 13 --negative-seed 44 --negative-seed 55 --negative-seed 34 --negative-seed 119 --negative-seed 299 --negative-seed 118 --negative-seed 121 --negative-seed 116 --negative-seed 123 --negative-seed 154 --negative-seed 162 --negative-seed 185 --negative-seed 204 --negative-seed 41 --negative-seed 197 --negative-seed 251 --negative-seed 254 --negative-seed 24 --negative-seed 274 --negative-seed 392 --negative-seed 74 --negative-seed 407 --negative-seed 410 --negative-seed 11 --negative-seed 76 --negative-seed 75 --negative-seed 78 --negative-seed 126 --negative-seed 221 --negative-seed 98 --negative-seed 69 --negative-seed 270 --negative-seed 257 --negative-seed 311 --negative-seed 141 --negative-seed 71 --negative-seed 214 --negative-seed 103 --negative-seed 282 --negative-seed 290 --negative-seed 73 --negative-seed 125 --negative-seed 298 --negative-seed 112 --negative-seed 226 --seconds 120 --witness /tmp/circuit112b.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-2-43-mask0-postmask-frontier-111.json.gz
h=fd1c1bd2500b389309bc3478ea56ca145267c6d57f2142b0b4c611eec1dfb3c8
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-2-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-112.jsonl.gz" --pair 2 43 --mask 0 >/tmp/disc112
python -u "$p" verify "$f" "$h" "$s-grouped-112.jsonl.gz" --pair 2 43 --mask 0 --output /tmp/left112.gz >/tmp/ver112
h=$(gzip -dc /tmp/left112.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left112.gz "$h" "$s-weighted-112.jsonl.gz" --pair 2 43 --mask 0 >/tmp/wgt112
python -u "$p" verify /tmp/left112.gz "$h" "$s-weighted-112.jsonl.gz" --pair 2 43 --mask 0 --output /tmp/last112.gz >/tmp/end112
if grep -q 'union, maximal 0 0 0 0' /tmp/end112; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-111.json.gz" "bdd462f0072d09bbc3f652d16cdac691679c9017e5cd05e1f0d5aaeba7ff128a" 112 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --skip-empty --ledger "$s-grouped-112.jsonl.gz" --ledger "$s-weighted-112.jsonl.gz" >/tmp/all112
fi
python research/order3_case35_masked_certificate_cover.py "$f" fd1c1bd2500b389309bc3478ea56ca145267c6d57f2142b0b4c611eec1dfb3c8 "$s-grouped-112.jsonl.gz" "$s-weighted-112.jsonl.gz" --case 2 43 0
OPENBLAS_NUM_THREADS=1 python research/order3_case35_two43_affine_trace.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneMatchingTraceFourDeficit.lean research/statements/PlaneMatchingTraceFourDeficit.txt check
```
