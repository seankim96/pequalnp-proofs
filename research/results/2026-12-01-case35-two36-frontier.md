# L-meta-2625 · checkpoint 111 · OR of wires 2 and 36

Start from fork commit 65aef8bc65e6bd4d6321672bda1127210b5e3b48. The project export at 2026-11-30T23:27:36.530Z recorded L-meta-2625 as conjectural. The desk paused new assignments and reported zero held by seankim96. This session had no lease. At the start the fork had 156 branch heads, the author had no open upstream PRs, and merged PRs #7762 and #8170 had accepted checks and no outstanding changes.

## Conditional sixth-AND exclusion

Fix case 35 through OR(39,40), AND(7,41), AND(3,15), OR(12,42), and then the unmasked OR(2,36). Retain exactly 19 ANDs reading guard wire 32, ten ordinary ANDs and at most 19 suffix ORs. The checkpoint-110 frontier had 104 independent and 16 dependent products for ordinary AND six, six shared, with 114 distinct columns and 58 maximal representatives. Its uncompressed SHA-256 is afe999c4225efb3340aa4d8cdcb1b6fc9afe5f2f19c2facf669d1553f0dfcb59.

Four-worker integer packing discovery used groups of four and bisected four failed groups. The resulting 19 certificates cover all 114 products on the 52 positive and 468 negative rows. Fifteen force at least 20 suffix ORs and four force at least 21. No survivor required weighted discovery. Solving the exact subcover over these certificates gives a minimum of 17 certificates. The cumulative census independently checked the remaining counts for this column.

Direct 63-gate SAT searches fixed the physical prefix and allowed at least 19 guard reads. The 180-second run seeded five specified negatives along with all positives. The 120-second run additionally seeded the 81 negative rows occurring in minimum joint comparison suites. Both returned **UNKNOWN** with zero decoded candidates. The conditional exclusion does not settle the unrestricted 63-gate question.

## Positive and negative rows needed simultaneously

For each target and each of 46 donor wires, compare the plain and guard-masked output to the target. A requirement contains the positive rows on which the donor misses a target bit, together with the negative rows on which the donor introduces a spurious bit. A suite must hit every requirement. The reconstruction script reduces the 10,488 joint comparisons to 5,629 distinct sets and then 64 inclusion-minimal sets. The 1,472 dependent-family comparisons give 842 distinct sets and 27 minimal ones. Both resulting finite mask lists are checked against the Lean constants.

The Lean theorem proves separate lower bounds valid for **every** covering suite, with a single suite attaining both bounds. For the joint family the bounds are **37 positive and two negative rows**. For the dependent family they are **seven positive and two negative rows**. Pairwise disjoint monochromatic requirements force an injection from each packing into the rows of its color. Explicit finite sets attain the bounds. HiGHS discovery used a 30-second limit per binary set-cover and disjoint-packing model. The proof uses the integer witnesses. These are minima for tests comparing the listed columns, not counts of required gates.

Exact enumeration gives 616 joint optima. They share 35 positive rows. Choose one of rows 8 and 16 and one of rows 40 and 41. Row 8 permits negative row 400 or 455, and row 16 permits negative row 128 or 445. Then choose any one of the same 77 remaining negative alternatives listed below. This gives 4 × 2 × 77 suites. In the dependent family the 16,632 optima factor into eight positive choices and independent choices from 27 and 77 negatives. All row numbers here are zero-based in the 520-row concatenation. The direct solver takes negative indices relative to row 52. Two enumeration methods independently verify the counts: branching on the smallest unhit requirement and enumerating transversals of the Lean packing at equality.

The independent family alone admits 2,813 optimum suites of 39 rows, including one with no negatives. Among ten additional dependent products, any of 16 particular pairs forces at least two negatives even when all positives are available. One product never suffices. Four of the target pairs recover exactly the same 616 joint optimum suites. The replay checks equality by inclusion and exact cardinality. Recovering the entire joint covering predicate requires at least four additions, with seven minimum four-target sets. For the negative-row test, the purely negative requirements must have empty common intersection. For full equivalence, every joint minimal requirement must have a provider: if one is missing, its complement hits every retained requirement. The replay searches target subsets in increasing size for both conditions.

## Checker and restart

Pinned Lean 4.36.0, upstream 8a4aaf7558f16ea6c9a324c9236ddabc07f29768. One-file fork commit 5b9f17ab43fd19d5770e5eeb06175677d45e8766. The first implementation checked color separately at each of the 520 row indices. It compiled, but its checker process exited 137 without a verdict. The revised proof uses the low 52 bits of each packing mask to establish its color. The checker matched the auxiliary statement and rechecked its kernel dependencies. There was no matching posted desk unit or eligible cut for an upstream PR.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35TwoThirtySixSignedTestMinima; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2166 constants
PlaneCase35TwoThirtySixSignedTestMinima 95 verified source hashes
group size, passed: [((2, True), 1), ((4, False), 4), ((4, True), 10)]
group size, passed: [((2, True), 8)]
floor histogram [(20, 15), (21, 4)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 114 19 17
one-based lines across the supplied ledgers [1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(2,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(2,36) with at least 19 ANDs reading wire 32: UNKNOWN, 139 encoded rows, 0 decoded candidates
combined targets / comparisons / unique / minimal / minimum / counts by negative rows 114 10488 5629 64 39 (0, 0, 616)
common positive rows [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 20, 21, 23, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 46, 47, 49, 50, 51]
positive alternatives [[8, 40], [8, 41]] negative factors [[400, 455], [59, 63, 67, 69, 70, 95, 101, 107, 108, 110, 125, 127, 130, 136, 138, 139, 150, 157, 167, 172, 176, 177, 180, 192, 196, 199, 222, 232, 237, 247, 253, 254, 256, 260, 264, 266, 267, 269, 274, 278, 282, 286, 287, 294, 297, 301, 306, 307, 312, 313, 324, 333, 336, 337, 338, 341, 347, 350, 355, 356, 364, 369, 372, 374, 375, 377, 379, 380, 381, 385, 386, 387, 388, 389, 390, 391, 392]]
positive alternatives [[16, 40], [16, 41]] negative factors [[128, 445], [59, 63, 67, 69, 70, 95, 101, 107, 108, 110, 125, 127, 130, 136, 138, 139, 150, 157, 167, 172, 176, 177, 180, 192, 196, 199, 222, 232, 237, 247, 253, 254, 256, 260, 264, 266, 267, 269, 274, 278, 282, 286, 287, 294, 297, 301, 306, 307, 312, 313, 324, 333, 336, 337, 338, 341, 347, 350, 355, 356, 364, 369, 372, 374, 375, 377, 379, 380, 381, 385, 386, 387, 388, 389, 390, 391, 392]]
dependent targets / comparisons / unique / minimal / minimum / counts by negative rows 16 1472 842 27 9 (0, 0, 16632)
common positive rows [4, 16, 27, 49]
positive alternatives [[0, 20, 40], [0, 20, 41], [0, 22, 40], [0, 22, 41], [1, 20, 40], [1, 20, 41], [1, 22, 40], [1, 22, 41]] negative factors [[55, 56, 57, 58, 60, 68, 128, 129, 173, 174, 227, 228, 229, 231, 238, 400, 401, 402, 403, 412, 413, 414, 444, 445, 454, 455, 470], [59, 63, 67, 69, 70, 95, 101, 107, 108, 110, 125, 127, 130, 136, 138, 139, 150, 157, 167, 172, 176, 177, 180, 192, 196, 199, 222, 232, 237, 247, 253, 254, 256, 260, 264, 266, 267, 269, 274, 278, 282, 286, 287, 294, 297, 301, 306, 307, 312, 313, 324, 333, 336, 337, 338, 341, 347, 350, 355, 356, 364, 369, 372, 374, 375, 377, 379, 380, 381, 385, 386, 387, 388, 389, 390, 391, 392]]
independent targets / comparisons / unique / minimal / minimum / counts by negative rows 104 9568 5135 66 39 (1, 156, 2656)
minimum-suite equivalence: minimum additional targets / number of cores 2 4
lower least added dependent targets / number of minimum cores / one example 2 16 ['0x2000000010020', '0xc43f80088f8007f801c00fffff800003fffadeffd87fffbfffff4c2227303fe20fffffa04003c41fffffc19007fffffc0081ffffffffffffe808000000ff010000']
full least added dependent targets / number of minimum cores / one example 4 7 ['0x2000000010020', '0xcc8402418950000400038321a028016000040036d016c000880001800008000000210000000000002000000010100', '0xc43f80088f8007f801c00fffff800003fffadeffd87fffbfffff4c2227303fe20fffffa04003c41fffffc19007fffffc0081ffffffffffffe808000000ff010000', '0xffffffe88880043801c00e007f800003ffffffffffffffffffffffffa7303fe20f76ffa04003441ffdffc19007b87ffc0081ffda308fffffe80800f0000f010000']
ranks / sha256 10666 bdd462f0072d09bbc3f652d16cdac691679c9017e5cd05e1f0d5aaeba7ff128a
covered / residual / maximal 1589 996 865
mask / distinct / distinct missing / layouts missing 0 969 818 821
mask / distinct / distinct missing / layouts missing 1 897 214 234
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (2, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2651 332303 92 149 21 153 64 fd1c1bd2500b389309bc3478ea56ca145267c6d57f2142b0b4c611eec1dfb3c8
survivors with marginal but no common-pool coverage 0
```

Resume at the final nonempty next-case line above, using its candidate counts and SHA-256. Uncompressed checkpoint digests:

```text
12585fe885d847173728024e610245d2b7227ad3f3358e9257a1828df14e61b0  case35-h19-2-36-mask0-grouped-111.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-2-36-mask0-weighted-111.jsonl.gz
fd1c1bd2500b389309bc3478ea56ca145267c6d57f2142b0b4c611eec1dfb3c8  case35-h19-2-43-mask0-postmask-frontier-111.json.gz
bdd462f0072d09bbc3f652d16cdac691679c9017e5cd05e1f0d5aaeba7ff128a  case35-h19-postmask-ranks-111.json.gz
```

Reproduction from the research checkout (set CADICAL to the pinned binary). Run the checker against the clean upstream base with the matching proof and expected statement.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 2 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit111.txt --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 2 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --negative-seed 7 --negative-seed 11 --negative-seed 15 --negative-seed 17 --negative-seed 18 --negative-seed 43 --negative-seed 49 --negative-seed 55 --negative-seed 56 --negative-seed 58 --negative-seed 73 --negative-seed 75 --negative-seed 76 --negative-seed 78 --negative-seed 84 --negative-seed 86 --negative-seed 87 --negative-seed 98 --negative-seed 105 --negative-seed 115 --negative-seed 120 --negative-seed 124 --negative-seed 125 --negative-seed 128 --negative-seed 140 --negative-seed 144 --negative-seed 147 --negative-seed 170 --negative-seed 180 --negative-seed 185 --negative-seed 195 --negative-seed 201 --negative-seed 202 --negative-seed 204 --negative-seed 208 --negative-seed 212 --negative-seed 214 --negative-seed 215 --negative-seed 217 --negative-seed 222 --negative-seed 226 --negative-seed 230 --negative-seed 234 --negative-seed 235 --negative-seed 242 --negative-seed 245 --negative-seed 249 --negative-seed 254 --negative-seed 255 --negative-seed 260 --negative-seed 261 --negative-seed 272 --negative-seed 281 --negative-seed 284 --negative-seed 285 --negative-seed 286 --negative-seed 289 --negative-seed 295 --negative-seed 298 --negative-seed 303 --negative-seed 304 --negative-seed 312 --negative-seed 317 --negative-seed 320 --negative-seed 322 --negative-seed 323 --negative-seed 325 --negative-seed 327 --negative-seed 328 --negative-seed 329 --negative-seed 333 --negative-seed 334 --negative-seed 335 --negative-seed 336 --negative-seed 337 --negative-seed 338 --negative-seed 339 --negative-seed 340 --negative-seed 348 --negative-seed 393 --negative-seed 403 --seconds 120 --witness /tmp/circuit111b.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-2-36-mask0-postmask-frontier-110.json.gz
h=afe999c4225efb3340aa4d8cdcb1b6fc9afe5f2f19c2facf669d1553f0dfcb59
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-2-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-111.jsonl.gz" --pair 2 36 --mask 0 >/tmp/disc111
python -u "$p" verify "$f" "$h" "$s-grouped-111.jsonl.gz" --pair 2 36 --mask 0 --output /tmp/left111.gz >/tmp/ver111
h=$(gzip -dc /tmp/left111.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left111.gz "$h" "$s-weighted-111.jsonl.gz" --pair 2 36 --mask 0 >/tmp/wgt111
python -u "$p" verify /tmp/left111.gz "$h" "$s-weighted-111.jsonl.gz" --pair 2 36 --mask 0 --output /tmp/last111.gz >/tmp/end111
if grep -q 'union, maximal 0 0 0 0' /tmp/end111; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-110.json.gz" "8f0bef8089bf70f249be37d0a8025fe0637cbfb16aa7ab89d250c65ac4963557" 111 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --skip-empty --ledger "$s-grouped-111.jsonl.gz" --ledger "$s-weighted-111.jsonl.gz" >/tmp/all111
fi
python research/order3_case35_masked_certificate_cover.py "$f" afe999c4225efb3340aa4d8cdcb1b6fc9afe5f2f19c2facf669d1553f0dfcb59 "$s-grouped-111.jsonl.gz" "$s-weighted-111.jsonl.gz" --case 2 36 0
OPENBLAS_NUM_THREADS=1 python research/order3_case35_two36_signed_tests.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35TwoThirtySixSignedTestMinima.lean research/statements/PlaneCase35TwoThirtySixSignedTestMinima.txt check
```
