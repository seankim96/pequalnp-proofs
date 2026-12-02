# Checkpoint 145 · L-meta-2625 · unmasked OR(15,44) closes in the sixth-AND census

Parent 184554b5f1fb8c3c46a83e22425c282a2d0d1daa. The immutable [project map](https://data.pequalnp.com/data/map/overview.4d571ce5b291.json) generated 2026-12-02T09:23:09.435Z marks this unit conjectural. Checked 190 fork branch heads. No open author PR. PRs #7762 and #8170 both merged with ACCEPTED feedback and no requested change. This independent proof session held no lease.

## What closed

Case 35 with exactly 19 guard reads from wire 32, ten ordinary ANDs and at most 19 suffix ORs. After the inherited prefix with AND(3,15), OR(12,42), fix the next OR to the unmasked OR(15,44). The sixth ordinary AND product census allows two further variable ORs, independent or dependent, as in the archived enumeration. Checkpoint 144 left two independent products with one maximal representative. A single new pair of preload donors covers the anchor AND(3,15) and both products under signed dominance. Replaying the complete census leaves zero independent and zero dependent products for this choice. The third-column census now has 1,655 covered columns and 930 residual columns, of which 832 are maximal. Resume at the left-guarded OR(15 AND guard,44), mask 1. Its saved frontier has 181 independent and 92 dependent products, 230 distinct and 113 maximal. Other OR columns and other gate orders are still open.

## Why 144 rows suffice

Preloading the two certified columns leaves eight ordinary ANDs in the relaxation. Select 144 pairwise distinguishable negative rows with integer flag packings of total width 2301. A separate 115-row guard-false clique and 1,065 checked pair fibers constrain the exceptional operands. A pair fiber fixes both bits on at least 65 distinguishable rows. Selecting these bits at different receivers would allow at most 64 eight-bit signatures on its rows. The graph of such forced pairs on any actual port set thus has degree at most one. Exact enumeration of possible sets gives 72 triples, one quadruple and no quintuple. Orienting the two complementary operand traces gives at most two exceptional operands per trace. The inherited matching argument on more than 128 rows leaves at most two disjoint child-implies-parent edges per trace.

With two such edges, exactly 3×3×16 = 144 eight-bit words satisfy the implications. An injective 144-row trace uses all of them. Each parent is then true on 2×3×16 = 96 rows. No starting column has 96 ones on the chosen rows. A guard-masked operand is true on at most 88 of them. Neither parent can therefore be an exempt operand. This is the extra restriction missing from the previous cost calculation.

Charging the non-exempt root bits, the minimum total across 144 words is 312 for zero edges, 294 for one edge and 336 for two edges with the parent restriction. Direct enumeration and polynomial weight histograms agree on these minima. Every trace thus contributes at least 294. The combined mass is 2301 + 2×294 = 2889. Nineteen ORs would permit at most 144×(19+1) = 2880. Hence the certified OR floor is 20, nine scaled mass units beyond the 19-OR budget. This is a necessary cost bound for the restricted model.

## Verification and solver budgets

The single-file Lean theorem proves both the two parent frequencies and the 294 lower bound for **every** 144-element set of valid eight-bit words in the matching model, allowing any two named bits for exemption under its parent-frequency hypothesis. The proof sums the nonnegative deficit below weight three and the kernel checks the complete-domain cap of 138. The 520-row circuit certificate, the port constraints and the full product census are replayed separately by integer code. The theorem does not assert the unrestricted circuit lower bound.

SciPy/HiGHS used one thread and a 12-second limit per fixed clique cardinality. Fourteen cardinalities were tried. At 144 it returned status 0 and the stored 2301-width clique. The exact replay uses only the returned discrete witness; the solver's optimality claim is unnecessary. Independent pure-integer pair checks reconstructed the separating flag witnesses, row packings and port graph. Regenerating the discovery ledger gave byte-identical compressed output. Removing a row, duplicating a packed flag, or deleting the port-pair evidence each triggered the expected replay failure. A separate physical prefix SAT search, at least 19 guard reads, seeded all 52 positives and these 144 negatives with a 180-second budget. Its result was UNKNOWN (198 encoded rows, zero decoded candidates).

An initial concurrent checker and census run ended with process exit 137. Only completed reruns are reported below. Pinned Lean 4.36.0. Checker checkout 8107bd7567fb95beace18a8200901e8054d78065, checker and pinned definitions compared with upstream 4d9997a756cc30fc1b0276c6ad576ce73489b0a8. ACCEPTED (check): PEqualNP.Research.PlaneSaturatedMatching144; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2199 constants. Verified all 95 manifest source hashes. One-file fork branch head d3c4ecbc69fb3bbd13f64c7f17188d96ac0fbd4a. This is an independent auxiliary theorem, with no matching desk unit or authorized cut for upstream submission.

## Reproduction

```bash
export OPENBLAS_NUM_THREADS=1
python research/order3_case35_saturated_matching.py
python research/order3_case35_saturated_matching.py --discover /tmp/saturated-rebuilt.jsonl.gz
cmp /tmp/saturated-rebuilt.jsonl.gz research/results/case35-h19-15-44-mask0-saturated-145.jsonl.gz
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSaturatedMatching144.lean research/statements/PlaneSaturatedMatching144.txt check
set -eu
r=research/results
s=$r/case35-h19-15-44-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-144.json.gz" "e31ef5339786eb1cc1887d5925345dd51e658575c6fc709a3d80308ac7a5ad28" 145 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --skip-empty --ledger "$s-saturated-145.jsonl.gz" >/tmp/all145


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 15 44 --all-positives --negative-seed 3 --negative-seed 4 --negative-seed 5 --negative-seed 15 --negative-seed 16 --negative-seed 17 --negative-seed 19 --negative-seed 20 --negative-seed 22 --negative-seed 25 --negative-seed 33 --negative-seed 34 --negative-seed 35 --negative-seed 41 --negative-seed 42 --negative-seed 44 --negative-seed 46 --negative-seed 48 --negative-seed 51 --negative-seed 53 --negative-seed 55 --negative-seed 59 --negative-seed 60 --negative-seed 62 --negative-seed 63 --negative-seed 64 --negative-seed 65 --negative-seed 67 --negative-seed 68 --negative-seed 75 --negative-seed 76 --negative-seed 85 --negative-seed 86 --negative-seed 88 --negative-seed 91 --negative-seed 98 --negative-seed 99 --negative-seed 102 --negative-seed 103 --negative-seed 104 --negative-seed 106 --negative-seed 120 --negative-seed 121 --negative-seed 123 --negative-seed 134 --negative-seed 138 --negative-seed 140 --negative-seed 141 --negative-seed 143 --negative-seed 145 --negative-seed 146 --negative-seed 148 --negative-seed 158 --negative-seed 163 --negative-seed 164 --negative-seed 165 --negative-seed 176 --negative-seed 179 --negative-seed 185 --negative-seed 187 --negative-seed 188 --negative-seed 190 --negative-seed 192 --negative-seed 193 --negative-seed 196 --negative-seed 197 --negative-seed 198 --negative-seed 200 --negative-seed 204 --negative-seed 205 --negative-seed 213 --negative-seed 217 --negative-seed 218 --negative-seed 221 --negative-seed 224 --negative-seed 232 --negative-seed 241 --negative-seed 246 --negative-seed 248 --negative-seed 250 --negative-seed 251 --negative-seed 254 --negative-seed 257 --negative-seed 259 --negative-seed 260 --negative-seed 263 --negative-seed 264 --negative-seed 266 --negative-seed 269 --negative-seed 271 --negative-seed 273 --negative-seed 275 --negative-seed 279 --negative-seed 280 --negative-seed 281 --negative-seed 282 --negative-seed 283 --negative-seed 285 --negative-seed 287 --negative-seed 294 --negative-seed 296 --negative-seed 298 --negative-seed 300 --negative-seed 302 --negative-seed 303 --negative-seed 306 --negative-seed 311 --negative-seed 314 --negative-seed 316 --negative-seed 318 --negative-seed 325 --negative-seed 328 --negative-seed 329 --negative-seed 330 --negative-seed 333 --negative-seed 337 --negative-seed 348 --negative-seed 351 --negative-seed 364 --negative-seed 366 --negative-seed 368 --negative-seed 374 --negative-seed 375 --negative-seed 377 --negative-seed 378 --negative-seed 379 --negative-seed 381 --negative-seed 392 --negative-seed 402 --negative-seed 403 --negative-seed 407 --negative-seed 410 --negative-seed 413 --negative-seed 418 --negative-seed 427 --negative-seed 431 --negative-seed 435 --negative-seed 439 --negative-seed 442 --negative-seed 445 --negative-seed 446 --negative-seed 451 --negative-seed 454 --negative-seed 458 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit145.txt --solver "$CADICAL"
```

## Replay logs and next frontier

```text
independent / dependent / maximal 2 0 1
rows / width / complementary charge / OR floor 144 2301 588 20
edges / higher fibers 1065 0
k / guard-off 144 115
verified incompatible pairs / higher fibers 1065 0
possible exceptional subsets of sizes 0..max [(0, 1), (1, 47), (2, 1081), (3, 72), (4, 1)]
raw counts on selected rows [52, 51, 50, 47, 39, 38, 52, 0, 35, 46, 33, 42, 47, 15, 33, 35, 29, 57, 33, 42, 58, 35, 34, 31, 45, 28, 95, 82, 0, 0, 0, 0, 88, 0, 0, 0, 0, 0, 0, 95, 93, 143, 0, 0, 67] guard count 88
certificate packing sum 2301
case35-h19-15-44-mask0-saturated-145.jsonl.gz [(20, 1)]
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
fresh (3, 19, 2) 2706 340909 0 0 0
fresh (4, 19, 2) 2713 342337 0 0 0
fresh (5, 19, 2) 2713 342337 0 0 0
fresh (6, 19, 2) 2648 329538 0 0 0
fresh (8, 19, 2) 2713 342344 0 0 0
fresh (9, 19, 2) 2704 340538 0 0 0
fresh (10, 19, 2) 2713 342344 0 0 0
fresh (11, 19, 2) 2713 342344 0 0 0
fresh (13, 19, 2) 2711 341878 0 0 0
fresh (14, 19, 2) 2713 342344 0 0 0
fresh (15, 19, 2) 2709 341493 0 0 0
fresh (15, 19, 3) 2648 329548 0 0 0
fresh (16, 19, 2) 2713 342344 0 0 0
fresh (18, 19, 2) 2713 342344 0 0 0
fresh (19, 20, 1) 2707 341070 0 0 0
fresh (19, 21, 1) 2713 342337 0 0 0
fresh (19, 22, 1) 2713 342337 0 0 0
fresh (19, 23, 1) 2712 342115 0 0 0
fresh (19, 24, 1) 2706 340855 0 0 0
fresh (19, 25, 1) 2712 342115 0 0 0
fresh (19, 25, 3) 2649 329700 0 0 0
fresh (19, 26, 1) 2699 339407 0 0 0
fresh (19, 27, 1) 2702 340044 0 0 0
fresh (19, 30, 1) 2648 331608 0 0 0
fresh (19, 31, 1) 2648 331605 0 0 0
fresh (19, 33, 1) 2646 331138 0 0 0
fresh (19, 37, 1) 2647 331383 0 0 0
fresh (19, 38, 1) 2647 331383 0 0 0
fresh (0, 43, 0) 2646 331361 0 0 0
fresh (1, 43, 0) 2646 331397 0 0 0
fresh (2, 36, 0) 2649 331903 0 0 0
fresh (2, 43, 0) 2651 332303 0 0 0
fresh (3, 36, 0) 2646 331507 0 0 0
fresh (4, 36, 0) 2650 332381 0 0 0
fresh (4, 43, 0) 2652 332713 0 0 0
fresh (5, 36, 0) 2650 332381 0 0 0
fresh (5, 43, 0) 2652 332713 0 0 0
fresh (6, 36, 0) 2648 331658 0 0 0
fresh (6, 43, 0) 2650 332048 0 0 0
fresh (8, 36, 0) 2650 332381 0 0 0
fresh (8, 43, 0) 2652 332713 0 0 0
fresh (9, 36, 0) 2645 331300 0 0 0
fresh (10, 36, 0) 2650 332381 0 0 0
fresh (10, 43, 0) 2652 332713 0 0 0
fresh (11, 36, 0) 2650 332381 0 0 0
fresh (11, 43, 0) 2652 332713 0 0 0
fresh (13, 36, 0) 2648 331891 0 0 0
fresh (13, 42, 0) 2650 332250 0 0 0
fresh (13, 43, 0) 2650 332221 0 0 0
fresh (13, 44, 0) 2719 343562 0 0 0
fresh (14, 36, 0) 2650 332381 0 0 0
fresh (14, 36, 1) 2649 331883 0 0 0
fresh (14, 42, 0) 2652 332741 0 0 0
fresh (14, 42, 1) 2651 332339 0 0 0
fresh (14, 43, 0) 2652 332713 0 0 0
fresh (14, 43, 1) 2651 332287 0 0 0
fresh (14, 44, 0) 2721 344077 0 0 0
fresh (14, 44, 1) 2720 343677 0 0 0
fresh (15, 36, 0) 2647 331657 0 0 0
fresh (15, 36, 1) 2648 331646 0 0 0
fresh (15, 42, 0) 2649 332012 0 0 0
fresh (15, 42, 1) 2650 332096 0 0 0
fresh (15, 43, 1) 2651 332243 0 0 0
fresh (15, 44, 0) 2717 343196 0 0 0
ranks / sha256 12482 04a58e8b7558d13f01efc82293f3b2093499cd896208609c7c142e09608ca6e9
covered / residual / maximal 1655 930 832
mask / distinct / distinct missing / layouts missing 0 969 760 763
mask / distinct / distinct missing / layouts missing 1 897 197 214
mask / distinct / distinct missing / layouts missing 2 669 158 196
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (15, 44, 1) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2718 343282 208 181 92 230 113 20063dfabdb85a12716365fa916b6c175067fefbae450cb2f781a87250edd728
survivors with marginal but no common-pool coverage 0
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(15,44) with at least 19 ANDs reading wire 32: UNKNOWN, 198 encoded rows, 0 decoded candidates
```
