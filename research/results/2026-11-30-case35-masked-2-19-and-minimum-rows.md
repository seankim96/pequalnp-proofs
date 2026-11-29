# L-meta-2625 · guarded OR(2,19), 81 sixth-AND products

Checkpoint 82 follows 657f140ae1cc127bce4663a337edc798677d1896. The official map at 2026-11-29T18:24:56.993Z labels the assignment a conjecture. The targeted desk returned gap null (not open). No lease acquired, renewed or released. The fork had 110 branch refs and the owner had four upstream PRs. #7762 and #8170 remain merged, with checker acceptance and no requested changes.

## Ordered circuit exclusion

Case 35 with the fixed operations in the SAT command below, third OR column wire 2 OR (wire 19 AND guard 32), exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 suffix ORs. The 520 signed boundary inputs comprise 52 positives and 468 negatives. The parent frontier has 81 independent and 31 dependent products, 81 distinct and 38 maximal. Grouped discovery used four workers, initial width four and recursive bisection. Fifteen integer certificates cover the frontier. Ten give a floor of 20 suffix ORs and five give 21. Each exceeds the budget. The 12-second-per-objective weighted fallback had no residual products. The exact minimum subcover within this generated ledger is 14.

```text
group size, passed: [((2, False), 1), ((4, False), 3), ((4, True), 6)]
group size, passed: [((1, True), 2), ((2, False), 1), ((2, True), 5)]
group size, passed: [((1, True), 2)]
floor histogram [(20, 10), (21, 5)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 81 15 14
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
```

## Exact test-suite sizes for replacement by an existing wire

For each of these 81 target columns, try each of the 46 prefix wires, raw or masked by guard 32. There are 7,452 comparisons. Each comparison contributes a set of rows where it fails: a required positive missing at the output or a forbidden negative present there. Rejecting the entire menu is equivalent to hitting every such set. Removing duplicate masks and strict supersets yields 34 inclusion-minimal masks. The replay script derives these from the authenticated frontier and compares them to the literal masks in the Lean statement.

Lean proves both minimum sizes for the 34 masks. For the mixed-row problem an explicit set of 26 hits them all, and 26 disjoint masks require distinct chosen rows. Intersecting each mask with the first 52 row positions gives the positive-only problem. A 28-row cover and 28 disjoint projected requirements match. In both lower bounds an injection sends each packed requirement to a selected row that hits it. The kernel proof quantifies over every finite row set. The translation of the case's finite circuit data into those 34 masks is independently checked in Python.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskTwoMinimumRows; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1723 constants
```

The Python replay also finds 25 pairwise disjoint requirements supported entirely on positives. Hence every size-26 optimum uses exactly 25 positives and one negative: at least 25 positives are required, and using positives alone needs 28. For each of the 468 negatives, a finite exact search fixes it as the only negative and minimizes the remaining positives. There are 27 choices of negative yielding a size-26 suite. An independent enumeration chooses one positive from each packed requirement and intersects the residual masks to find every compatible negative. It gives exactly 216 suites: all combinations of eight positive sets and 27 negatives. These multiplicities are computational results; the Lean theorem proves the two minimum sizes. Row positions in the two displayed suites use positives-first indexing; the final list is zero-based within the negative family.

```text
targets, wires, signed comparisons, unique masks, minimal masks 81 46 7452 4147 34
all 26 [0, 2, 4, 6, 7, 9, 10, 11, 17, 18, 21, 24, 28, 30, 31, 32, 33, 34, 35, 36, 39, 46, 47, 50, 51, 71]
positive 28 [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 17, 18, 21, 24, 28, 30, 31, 32, 33, 34, 35, 36, 39, 46, 47, 49, 50, 51]
disjoint all-positive requirements 25
size / number of prescribed negatives [(26, 27), (27, 39), (28, 144), (29, 258)]
negative-family indices attaining 26 [19, 20, 21, 22, 23, 24, 33, 35, 36, 89, 90, 91, 96, 131, 132, 133, 134, 187, 189, 190, 191, 237, 363, 364, 365, 369, 395]
size-26 suites / positive parts / negative choices 216 8 27
multiplicity per eligible negative [(8, 27)]
```

Independent SciPy HiGHS cross-check of the mixed optimum with a 60-second time limit, 520 binary variables, 34 constraints and zero relative gap:

```text
unique / minimal row clauses 4147 34
HiGHS status / objective / dual 0 26.0 26.0
verified covering rows 26 [1, 3, 4, 6, 7, 9, 10, 11, 17, 18, 21, 25, 28, 30, 31, 32, 33, 34, 35, 36, 39, 46, 47, 50, 51, 447]
```

Lean 4.36.0, project check mode, checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906; source, imports and manifest digests verified. The toolchain, Lake configuration and verifier files were unchanged at upstream 0d07a2c4ff8052ef852449d327961d1dd48a2631. [One-file proof](https://github.com/seankim96/pequalnp-proofs/commit/7b6cbeb48f8316bc1620d2d7d5e117a4adfdf9e3) · [Comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-mask-two-minimum-rows).

## Physical search and next branch

Physical SAT fixes the prefix ending AND(19,32), OR(2,45), uses at least 19 guard reads and turns on the operator/shared-guard bounds. Both runs include all positives. The second uses negative-family row 395, the sole negative in the HiGHS optimum. Each used 90 seconds of pinned CaDiCaL budget. The physical SAT verdicts are UNKNOWN; the unrestricted 63-gate problem remains open.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(2,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(2,45) with at least 19 ANDs reading wire 32: UNKNOWN, 55 encoded rows, 0 decoded candidates
case35-h19-2-19-mask2-grouped-82.jsonl.gz [(20, 10), (21, 5)]
case35-h19-2-19-mask2-weighted-82.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (19, 36, 1) 2646 331099 0 0 0
fresh (14, 19, 3) 2649 329697 0 0 0
fresh (16, 19, 3) 2649 329697 0 0 0
fresh (18, 19, 3) 2649 329697 0 0 0
fresh (19, 23, 3) 2649 329700 0 0 0
fresh (19, 42, 1) 2647 331358 0 0 0
fresh (19, 43, 1) 2646 331154 0 0 0
fresh (19, 44, 1) 2710 341629 0 0 0
fresh (36, 42, 0) 2648 331993 0 0 0
fresh (36, 43, 0) 2647 331849 0 0 0
fresh (36, 44, 0) 2648 331902 0 0 0
fresh (42, 43, 0) 2649 332204 0 0 0
fresh (43, 44, 0) 2650 332232 0 0 0
fresh (0, 19, 2) 2704 340472 0 0 0
fresh (1, 19, 2) 2703 340336 0 0 0
fresh (2, 19, 2) 2649 329697 0 0 0
ranks / sha256 9759 b520a11d1d0d7fc29ecf2151bc8275c50a3093c37c229b263cc11c070091cbd3
covered / residual / maximal 1499 1086 896
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 232 271
mask / distinct / distinct missing / layouts missing 3 531 30 49
double-masked maximal representatives 24
next / down-set (3, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2706 340909 113 190 45 210 98 1cf59ff137d029a15d9add186aaabc54c99fc442936d9a9725b4ed5b8b3a7892
survivors with marginal but no common-pool coverage 0
```

## Reproduction

CADICAL denotes the pinned toolchain's cadical. Archive digests are taken after decompression.

```sh
python research/order3_case35_mask_two_minimum_rows.py
s=research/results/case35-h19-2-19-mask2
python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-81.json.gz" 81cfb759269a6cb7ee55fdc17b1196cd938ce6f7f22d23634e9f75c86d43a832 "$s-grouped-82.jsonl.gz" --case 2 19 2
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 2 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 2 45 --all-positives --negative-seed 395 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
cd /path/to/research-checkout
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-2-19-mask2-postmask-frontier-81.json.gz
h=81cfb759269a6cb7ee55fdc17b1196cd938ce6f7f22d23634e9f75c86d43a832
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-2-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-82.jsonl.gz" --pair 2 19 --mask 2 >/tmp/disc82
python -u "$p" verify "$f" "$h" "$s-grouped-82.jsonl.gz" --pair 2 19 --mask 2 --output /tmp/left82.gz >/tmp/ver82
h=$(gzip -dc /tmp/left82.gz|sha256sum|cut -d' ' -f1)
python -u "$p" weighted /tmp/left82.gz "$h" "$s-weighted-82.jsonl.gz" --pair 2 19 --mask 2 >/tmp/wgt82
python -u "$p" verify /tmp/left82.gz "$h" "$s-weighted-82.jsonl.gz" --pair 2 19 --mask 2 --output /tmp/last82.gz >/tmp/end82
if grep -q 'union, maximal 0 0 0 0' /tmp/end82; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-81.json.gz" 7b24e43858205ec87dd5e910b6dfe8a36f2d990a2190c43373585ed36f40a6d4 82 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --ledger "$s-grouped-82.jsonl.gz" --ledger "$s-weighted-82.jsonl.gz" >/tmp/all82
fi
```

To replay the theorem, copy its source and expected statement to these paths in the pinned checkout and run:

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskTwoMinimumRows.lean research/statements/PlaneCase35MaskTwoMinimumRows.txt check
```
