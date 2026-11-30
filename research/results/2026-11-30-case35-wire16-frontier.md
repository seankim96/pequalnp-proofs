# L-meta-2625 · checkpoint 94 · wire 16

Parent research commit 67aec8c5f1b86cad1e1970dbc390266d643d402f. The November 30 project export and targeted desk query gave ('2026-11-30T06:28:48.487Z', [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]) and not_open / set_aside. The unit remains conjectural. No standard lease was taken or released. The 127 fork branch heads and four authored upstream PRs were inspected. PRs 7762 and 8170 are merged with acceptance comments and no change requests.

## Restricted circuit verdict

Case 35 fixes the third OR column to wire 16 OR (wire 19 AND guard 32), exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 suffix ORs. From checkpoint 93, 148 distinct sixth ordinary AND products (83 maximal) remained on the 52 positive and 468 negative boundary inputs. Grouped packing used four workers and groups of four, bisecting failed groups. Its 43 certificates left eight products, all dominated by one maximal product. A 12-second-per-objective weighted MILP found one additional certificate; exact integer replay forces at least 20 ORs for all eight. The branch is excluded under these restrictions. The minimum subcover of the 44 available certificates uses 40.

The separate physical 63-gate CaDiCaL search used the pinned solver for 180 seconds, all positives, five selected negative seeds, operator bounds, shared guard budget and at least 19 guard reads. Verdict UNKNOWN; no circuit witness. No unrestricted lower bound follows.

## Test-suite lemma

The 148 targets times 46 donors in both guard states give 13,616 comparisons, 8,266 distinct mismatch masks and 71 inclusion-minimal masks. The official checker accepted the exact minimum over the literal 71 masks. The integer replay reconstructs these literals from the authenticated frontier. Forty-two rows are forced, and at least four more rows are needed; an explicit 46-row set attains the bound. Profile counting and inclusion-exclusion give 6,161 optimum suites of type (43 positive, 3 negative) and 6,015 of type (44, 2). HiGHS returned objective and dual bound 46 with a 60-second limit.

Pinned Lean 4.36.0, in check mode: ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskSixteenProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants. The manifest's 87 definition hashes and proof source were checked. One-file fork commit a8c35442fc1eb1cc1a1e98c4696a6e4bed1a913d is based on upstream bdbf93f2dfb0992c052f6801bd066b8ec32f09a1. No upstream PR for this unleased research case.

## First difference between fourteen and fifteen frontiers

One inclusion-minimal requirement is added to the previous 111. Its unique supplier in this frontier is target 108 (zero-based ascending column order) tested against raw donor 27. It permits one positive row (24) and 129 negatives to detect the mismatch. All 48 old optimal 55-row suites still meet it. Exact enumeration, plus CaDiCaL with 120 seconds per blocked-list check, verified completeness of the old list. With one suite unblocked the solver recovered it; with every suite blocked, it returned UNSAT. Those verdicts apply to row selection.

At 56 rows exactly 1,857,295 suites cover all old requirements while missing the new one. Each has 50 positive and six negative rows. The script checks a concrete separating witness, reconstructs the obstacle, and counts completions by branching on the first chosen row in a missed requirement. This is a finite computational count. HiGHS also found size 55 on the joint family (60-second budget) and 56 while avoiding the new obstacle (90-second budget).

## Resume

The 10,306-record rank archive covers 1,538 of 2,585 distinct third columns. The next nonempty frontier is (18,19,2), with 158 distinct candidates and 83 maximal representatives. SHA-256 of its decompressed JSON: 447c9cf2509e6f6cda7b1bf246bdd52dcb7c24c5afc0a72b8ad349082abf535c.

## Reproduction

From the research checkout with CADICAL pointing to the pinned executable:

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 16 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
cd /path/to/research-checkout
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-16-19-mask2-postmask-frontier-93.json.gz
h=b43a179b157d25ab90d02a11c7603018142e9c01271d58efff03ed94425d380d
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-16-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-94.jsonl.gz" --pair 16 19 --mask 2 >/tmp/disc94
python -u "$p" verify "$f" "$h" "$s-grouped-94.jsonl.gz" --pair 16 19 --mask 2 --output /tmp/left94.gz >/tmp/ver94
h=$(gzip -dc /tmp/left94.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left94.gz "$h" "$s-weighted-94.jsonl.gz" --pair 16 19 --mask 2 >/tmp/wgt94
python -u "$p" verify /tmp/left94.gz "$h" "$s-weighted-94.jsonl.gz" --pair 16 19 --mask 2 --output /tmp/last94.gz >/tmp/end94
if grep -q 'union, maximal 0 0 0 0' /tmp/end94; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-93.json.gz" e649f2eb224394f4eef9b10b040b1975386dfec6dfa179735727005a5c14a49c 94 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --skip-empty --ledger "$s-grouped-94.jsonl.gz" --ledger "$s-weighted-94.jsonl.gz" >/tmp/all94
fi
python research/order3_case35_masked_certificate_cover.py "$f" b43a179b157d25ab90d02a11c7603018142e9c01271d58efff03ed94425d380d "$s-grouped-94.jsonl.gz" "$s-weighted-94.jsonl.gz" --case 16 19 2
python research/order3_case35_mask_three_profile_minimum.py --wire 16
python research/order3_case35_wire16_distinguishing_suites.py --solver "$CADICAL"
```

With the module and its expected statement in the checker checkout, run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35MaskSixteenProfileMinimum.lean research/statements/PlaneCase35MaskSixteenProfileMinimum.txt check`.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(16,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
floor histogram [(20, 26), (21, 17)]
independent, dependent, union, maximal 8 4 8 1 81a91b544536811103e8a614e3c122f898c27a81536645e64dcae59b10372736
0x808c0000020119100024c0210260801801200004041210124001980800800018020004210000000608800000013005000 MILP statuses [(129, -8, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 148 44 40
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44]
targets / wires / comparisons / distinct / minimal 148 46 13616 8266 71
minimum and selected row indices 46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 71, 312]
forced positives / minimum for pure positive and pure negative clauses 42 43 0
positives / negatives / extendible positive sets / suites 43 3 1 6161
positives / negatives / extendible positive sets / suites 44 2 7 6015
positives / negatives / extendible positive sets / suites 45 1 0 0
positives / negatives / extendible positive sets / suites 46 0 0 0
physical comparisons / old and new minimal masks / positive and negative obstacle rows 286580 111 112 1 129
forced / additional / exact joint minimum 49 6 55
positives / negatives / joint suites 49 6 0
positives / negatives / joint suites 50 5 48
positives / negatives / joint suites 51 4 0
positives / negatives / joint suites 52 3 0
positives / negatives / joint suites 53 2 0
positives / negatives / joint suites 54 1 0
positives / negatives / joint suites 55 0 0
all but last blocked SAT, expected suite recovered
all blocked UNSAT
minimal added mask / originating triples (target index, donor index, masked) 0xf836fecd03f1803dc40000e554306303b3762005e880000ce40922c10550000001ad31763810000000d844200000000000000029cd2a4040104200000001000000 [(108, 27, 0)]
positives / negatives / joint suites 49 7 0
positives / negatives / joint suites 50 6 1857295
positives / negatives / joint suites 51 5 0
positives / negatives / joint suites 52 4 0
positives / negatives / joint suites 53 3 0
positives / negatives / joint suites 54 2 0
positives / negatives / joint suites 55 1 0
positives / negatives / joint suites 56 0 0
minimum distinguishing size / count 56 1857295
case35-h19-16-19-mask2-grouped-94.jsonl.gz [(20, 26), (21, 17)]
case35-h19-16-19-mask2-weighted-94.jsonl.gz [(20, 1)]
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
ranks / sha256 10306 996df559e7aaac7119aa460d68ae98bd52962cdf175e0efa0da33a1f3d5cc177
covered / residual / maximal 1538 1047 883
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 230 250
mask / distinct / distinct missing / layouts missing 2 669 194 233
mask / distinct / distinct missing / layouts missing 3 531 24 40
double-masked maximal representatives 22
next / down-set (18, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342344 23 158 23 158 83 447c9cf2509e6f6cda7b1bf246bdd52dcb7c24c5afc0a72b8ad349082abf535c
survivors with marginal but no common-pool coverage 0
```
