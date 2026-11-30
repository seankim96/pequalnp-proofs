# L-meta-2625 · checkpoint 110 · OR of wires 1 and 43

The authenticated input is checkpoint 109, commit 945f1c25765d0e934f9e171a453401f1a5b3e4af. The project export generated at 2026-11-30T22:24:32.906Z classified L-meta-2625 as conjectural. The desk paused new assignments and reported zero leases held by seankim96. No lease was acquired. The fork had 155 branch heads at the start. The author had no open upstream PRs. PRs #7762 and #8170 were merged after accepted checks and neither had an outstanding review request.

## Sixth ordinary AND under OR(1,43)

Fix case 35 through OR(39,40), AND(7,41), AND(3,15), OR(12,42), then OR(1,43) with guard mask zero. Use exactly 19 AND gates reading guard wire 32, ten ordinary AND gates and at most 19 suffix OR gates in the conditional enumeration. The checkpoint-109 frontier contained 157 independent and 26 dependent sixth-AND products. One occurs in both families, giving 182 products and 60 maximal representatives on 52 positive and 468 negative rows. Its uncompressed SHA-256 is 3ebf2215170af4ca1ccfde1649a436a3fddfafaf7e482ad7d1e8328f715276c6.

Deterministic packing discovery used four workers and groups of size four, bisecting failed groups. Integer replay of 25 certificates excluded 178 products. Four dependent products survived, with the sole maximal representative 0x100210. The weighted HiGHS search allowed 12 seconds per model on one solver thread. Retained parameters and statuses appear below. The fourth model returned a witness. Its exact replay gave a floor of 20 suffix ORs and removed the final four products. Across both ledgers, 18 certificates give a floor of 20 and eight give 21. A minimum subcover within these 26 certificates uses 23.

The weighted certificate uses 128 packing rows. Holding the guard and operand witnesses fixed, 97 of those rows suffice if chosen by descending packing width. Their width is 1699 and the trace contributes at least 280, giving ceil((1699 + 280) / 97) − 1 = 20. Integer replay also accepts the most adverse 108-row choice. Any 20 packing rows may be removed. At 107 retained rows the minimum width is 1804, one below the threshold of 1805 for this argument. The replay also counts the passing 97-row subsets by weight. These are packing-row counts within the certificate. The guard and operand side conditions use additional negative rows.

Two separate 63-gate circuit queries fixed the physical prefix and allowed at least 19 guard reads. The first used all positives plus five explicit negative seeds (180 seconds). The second also seeded every negative packing row from the weighted certificate (120 seconds). Both returned **UNKNOWN**, with zero decoded candidates. The unrestricted 63-gate question remains open.

## Minimum test rows for the mixed family

The 46 sources, each in plain and guard-masked output mode, give 92 comparisons per target. Comparing a source to a target yields the set of positive rows missed by that source together with the negative rows on which it gives a spurious positive relative to that target. A good test suite hits each mismatch set. Strict supersets may be dropped. The replay reconstructs the Lean literals from the circuit frontier.

| Target family | Products | Comparisons | Distinct sets | Minimal sets | Minimum rows | Optimum suites |
|---|---:|---:|---:|---:|---:|---:|
| Independent | 157 | 14,444 | 7,384 | 78 | 41 | 3,607 |
| Dependent | 26 | 2,392 | 974 | 12 | 4 | 174 |
| Union | 182 | 16,744 | 8,292 | 75 | 41 | 402 |

Lean proves the matching lower and upper bounds for the union and dependent-only mask families. One requirement forces a choice between rows 4 and 9. After either choice there are 40 disjoint requirements avoiding the chosen row in the union, and three in the dependent family. Their witnesses must be distinct even after erasing the pivot. Explicit 41-row and four-row suites give the upper bounds. Discovery used binary HiGHS models with a 30-second limit per cover or packing, and at most ten seconds per pivot-conditioned packing. The checker uses integer witnesses.

The independent-only floor and the suite counts use an exact integer enumeration. It branches on the first selected row in a shortest remaining requirement, prunes by a disjoint lower bound and counts solutions by their number of negative rows. At the formal minima, a second enumeration selects one row from each Lean packing block and deduplicates across the two pivot choices. Both counts agree. Exactly 39 rows are common to all 402 joint optimum suites, including 35 singleton-forced rows. Forbidding any singleton makes a cover impossible. Forbidding row 1 or 4 alone raises the minimum to 42, and forbidding 9 or 20 alone raises it to 44. Every other individual deletion preserves a 41-row suite. No suite can omit two of 4, 9 and 20 because all three corresponding two-row requirements occur. The dependent-only family has one row common to all its optima, row 20. Forbidding it raises the minimum to five.

Relative to the independent family the dependent products supply six new minimal requirements. Four of the 25 additional target columns suffice and are necessary to preserve the entire joint covering predicate. The replay solves the exact set cover of providers for the six requirements. If a minimal requirement has no provider, its complement hits all retained requirements and misses that one. The input has one shared target which is already included in the independent base.

## Checks and restart

Pinned Lean 4.36.0, upstream a56415ab8570a6bd4457ab90de95bbc1e639ad21. Local checker verdict on the auxiliary statement and manifest source hash verification:

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35OneFortyThreeProfileMinima; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2160 constants
PlaneCase35OneFortyThreeProfileMinima 95 verified source hashes
```

The standalone proof is fork commit 773a646e7ccfb1a89a5e0f36076e7efe0e2090ce. The project accepts upstream PRs for posted desk statements and eligible cuts. This finite test-suite lemma has neither submission category. Results for the unrestricted lower bound remain conjectural.

```text
group size, passed: [((4, False), 5), ((4, True), 10)]
group size, passed: [((2, False), 6), ((2, True), 4)]
group size, passed: [((1, False), 1), ((1, True), 11)]
floor histogram [(20, 17), (21, 8)]
independent, dependent, union, maximal 0 4 4 1 39e32cb8f6901870a8388f07c2801b5bb9e5144e66db6a21d2201c9a4ce80841
0x100210 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 182 26 23
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 25, 26]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(1,43) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(1,43) with at least 19 ANDs reading wire 32: UNKNOWN, 186 encoded rows, 0 decoded candidates
independent targets / comparisons / distinct / minimal / minimum 157 14444 7384 78 41
minimum suites / counts by negative rows 3607 (0, 44, 3563)
selected pivot rows / minimum / minimum suites [((), 43, 39103), ((9,), 41, 994), ((4,), 43, 518), ((4, 9), 41, 2613)]
dependent targets / comparisons / distinct / minimal / minimum 26 2392 974 12 4
minimum suites / counts by negative rows 174 (0, 12, 162)
rows in every minimum suite [20]
rows used in some minimum suite 37
deleted nonsingleton backbone rows / minimum and count (20,) (5, 6)
selected pivot rows / minimum / minimum suites [((), None, 0), ((9,), 4, 6), ((4,), 4, 162), ((4, 9), 4, 6)]
combined targets / comparisons / distinct / minimal / minimum 182 16744 8292 75 41
minimum suites / counts by negative rows 402 (0, 6, 396)
rows in every minimum suite [0, 1, 3, 4, 5, 6, 7, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51]
rows used in some minimum suite 112
deleted nonsingleton backbone rows / minimum and count (1,) (42, 102)
deleted nonsingleton backbone rows / minimum and count (4,) (42, 30)
deleted nonsingleton backbone rows / minimum and count (9,) (44, 51728)
deleted nonsingleton backbone rows / minimum and count (20,) (44, 3594)
deleted nonsingleton backbone rows / minimum and count (1, 4) (42, 30)
deleted nonsingleton backbone rows / minimum and count (1, 9) (44, 48428)
deleted nonsingleton backbone rows / minimum and count (1, 20) (44, 3594)
deleted nonsingleton backbone rows / minimum and count (4, 9) (None, 0)
deleted nonsingleton backbone rows / minimum and count (4, 20) (None, 0)
deleted nonsingleton backbone rows / minimum and count (9, 20) (None, 0)
deleted nonsingleton backbone rows / minimum and count (1, 4, 9) (None, 0)
deleted nonsingleton backbone rows / minimum and count (1, 4, 20) (None, 0)
deleted nonsingleton backbone rows / minimum and count (1, 9, 20) (None, 0)
deleted nonsingleton backbone rows / minimum and count (4, 9, 20) (None, 0)
deleted nonsingleton backbone rows / minimum and count (1, 4, 9, 20) (None, 0)
selected pivot rows / minimum / minimum suites [((), None, 0), ((9,), 42, 30), ((4,), 44, 51728), ((4, 9), 41, 402)]
new minimal requirements / extra dependent targets / minimum needed 6 25 4
one minimum set of additional target columns ['0x100210', '0x100000100200', '0xa8f89675851f88bac0d000e800000000000000000000000002738bb420a1f5400d203c64e2e2d808406da03e001400c0014001510001000100000000210', '0x199f8b4f5841f00bac0d000e800000000000000000000000002f303b420a1f5400d203c40e2e2d808006da03e001000c0014001510001000100000000210']
97 retained packing rows: width threshold / least / greatest / passing subsets / all 1661 1624 1699 145639528156652555197810292153 487523932866731766328239100800
worst-case retained threshold / arbitrary packing rows removable 108 20
retained / worst width / width needed for floor 20 107 1804 1805
retained / worst width / width needed for floor 20 108 1822 1819
ranks / sha256 10647 8f0bef8089bf70f249be37d0a8025fe0637cbfb16aa7ab89d250c65ac4963557
covered / residual / maximal 1587 998 866
mask / distinct / distinct missing / layouts missing 0 969 820 823
mask / distinct / distinct missing / layouts missing 1 897 216 236
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (2, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2649 331903 132 104 16 114 58 afe999c4225efb3340aa4d8cdcb1b6fc9afe5f2f19c2facf669d1553f0dfcb59
survivors with marginal but no common-pool coverage 0
```

Resume with (2, 36, 0). The final next-case line gives the independent/dependent counts, their union, maximal representatives and digest. Checkpoint archive SHA-256 values are over the uncompressed bytes:

```text
b04e8d5d910333e3900485892882f20968fec08905e43cd4d28961521ae9af82  case35-h19-1-43-mask0-grouped-110.jsonl.gz
13d1e267bebb14797eac4830205d5c64c21a4d7c5be62490613a08e4d0437afe  case35-h19-1-43-mask0-weighted-110.jsonl.gz
afe999c4225efb3340aa4d8cdcb1b6fc9afe5f2f19c2facf669d1553f0dfcb59  case35-h19-2-36-mask0-postmask-frontier-110.json.gz
8f0bef8089bf70f249be37d0a8025fe0637cbfb16aa7ab89d250c65ac4963557  case35-h19-postmask-ranks-110.json.gz
```

To reproduce, run the research commands in the research checkout and use the pinned CaDiCaL path. Run the checker from the upstream base with the proof file and the matching statement.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 1 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit110.txt --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 1 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --negative-seed 3 --negative-seed 4 --negative-seed 5 --negative-seed 7 --negative-seed 15 --negative-seed 16 --negative-seed 17 --negative-seed 19 --negative-seed 20 --negative-seed 21 --negative-seed 22 --negative-seed 25 --negative-seed 33 --negative-seed 34 --negative-seed 35 --negative-seed 42 --negative-seed 44 --negative-seed 46 --negative-seed 48 --negative-seed 51 --negative-seed 55 --negative-seed 59 --negative-seed 60 --negative-seed 62 --negative-seed 63 --negative-seed 65 --negative-seed 67 --negative-seed 75 --negative-seed 76 --negative-seed 86 --negative-seed 88 --negative-seed 98 --negative-seed 99 --negative-seed 103 --negative-seed 104 --negative-seed 106 --negative-seed 120 --negative-seed 121 --negative-seed 123 --negative-seed 138 --negative-seed 140 --negative-seed 141 --negative-seed 143 --negative-seed 145 --negative-seed 146 --negative-seed 158 --negative-seed 163 --negative-seed 164 --negative-seed 165 --negative-seed 178 --negative-seed 185 --negative-seed 187 --negative-seed 188 --negative-seed 190 --negative-seed 192 --negative-seed 197 --negative-seed 198 --negative-seed 200 --negative-seed 205 --negative-seed 213 --negative-seed 221 --negative-seed 224 --negative-seed 232 --negative-seed 233 --negative-seed 241 --negative-seed 246 --negative-seed 250 --negative-seed 251 --negative-seed 254 --negative-seed 257 --negative-seed 258 --negative-seed 260 --negative-seed 262 --negative-seed 263 --negative-seed 264 --negative-seed 266 --negative-seed 268 --negative-seed 269 --negative-seed 270 --negative-seed 273 --negative-seed 274 --negative-seed 278 --negative-seed 281 --negative-seed 282 --negative-seed 283 --negative-seed 285 --negative-seed 287 --negative-seed 288 --negative-seed 294 --negative-seed 296 --negative-seed 298 --negative-seed 299 --negative-seed 300 --negative-seed 303 --negative-seed 306 --negative-seed 311 --negative-seed 314 --negative-seed 316 --negative-seed 321 --negative-seed 325 --negative-seed 328 --negative-seed 329 --negative-seed 330 --negative-seed 333 --negative-seed 337 --negative-seed 348 --negative-seed 360 --negative-seed 363 --negative-seed 364 --negative-seed 366 --negative-seed 367 --negative-seed 368 --negative-seed 377 --negative-seed 379 --negative-seed 381 --negative-seed 392 --negative-seed 402 --negative-seed 410 --negative-seed 413 --negative-seed 427 --negative-seed 431 --negative-seed 442 --negative-seed 445 --negative-seed 446 --negative-seed 451 --negative-seed 454 --negative-seed 458 --negative-seed 463 --seconds 120 --witness /tmp/weighted-seed110.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-1-43-mask0-postmask-frontier-109.json.gz
h=3ebf2215170af4ca1ccfde1649a436a3fddfafaf7e482ad7d1e8328f715276c6
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-1-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-110.jsonl.gz" --pair 1 43 --mask 0 >/tmp/disc110
python -u "$p" verify "$f" "$h" "$s-grouped-110.jsonl.gz" --pair 1 43 --mask 0 --output /tmp/left110.gz >/tmp/ver110
h=$(gzip -dc /tmp/left110.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left110.gz "$h" "$s-weighted-110.jsonl.gz" --pair 1 43 --mask 0 >/tmp/wgt110
python -u "$p" verify /tmp/left110.gz "$h" "$s-weighted-110.jsonl.gz" --pair 1 43 --mask 0 --output /tmp/last110.gz >/tmp/end110
if grep -q 'union, maximal 0 0 0 0' /tmp/end110; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-109.json.gz" "58ea469be2cb47058346d8edb3aa438a05aba6885659bb3e6026b5958975fa7a" 110 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --skip-empty --ledger "$s-grouped-110.jsonl.gz" --ledger "$s-weighted-110.jsonl.gz" >/tmp/all110
fi
python research/order3_case35_masked_certificate_cover.py "$f" 3ebf2215170af4ca1ccfde1649a436a3fddfafaf7e482ad7d1e8328f715276c6 "$s-grouped-110.jsonl.gz" "$s-weighted-110.jsonl.gz" --case 1 43 0
OPENBLAS_NUM_THREADS=1 python research/order3_case35_one43_profile_minima.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35OneFortyThreeProfileMinima.lean research/statements/PlaneCase35OneFortyThreeProfileMinima.txt check
```
