# L-meta-2625 · checkpoint 105 · wire 31

December 1, 2026 KST. Started at 4b228b5dba181eaaf51d78d15c46342a8342859f. Regenerated both missing checkpoint 104 certificate ledgers, rank archive and next frontier. Their restoration is at 7bee6fc9088d8b4fdfb308e469a680357183b441. The 41-product frontier matches its previously published SHA-256. The public export at 2026-11-30T17:21:52.248Z marked L-meta-2625 conjectural. Its desk endpoint returned not_open / set_aside. No lease was acquired or changed. Checked 148 fork branches, no open upstream PRs by seankim96, and no outstanding changes on accepted, merged PRs #7762 and #8170.

## Physical subcase

Case 35, third OR (19,31,1) supplies wire 31 OR (wire 19 AND guard wire 32). Exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 suffix ORs. On the original 52 positive and 468 negative rows, all 41 independent candidates (30 maximal) fail: eleven grouped integer witnesses certify a floor of 20 suffix ORs. Every one of the eleven is needed to cover these products within this ledger. No weighted MILP was required. The cumulative census covers 1574 of 2,585 distinct third columns, with 1011 remaining (871 maximal). Resume at (19, 33, 1), with 24 independent, 1 dependent, 25 distinct and 22 maximal candidates. Digest of the next frontier: cb22f6399cc50c60a87a91a8f42adabe6f8b1d56cfc32cc9cc2e48ada2a6fb45.

Direct 63-gate synthesis with the same fixed physical prefix but at least 19 guard reads used the pinned CaDiCaL binary with a 180-second wall limit. Outcome UNKNOWN, 59 rows encoded, zero candidates decoded. The unrestricted 63-gate lower bound remains open.

## Finite row suites

There are 41 targets, 46 donors and two output modes. The 3,772 comparisons give 2,503 distinct mismatch masks and 38 inclusion-minimal masks. Integer replay reconstructs these from the authenticated frontier and matches every literal in the concrete Lean statement.

For the 38 masks, precisely two suites have size at most 30. Each contains the same 29 mandatory rows and either row 2 or row 3. This gives an exact minimum of 30. Singletons force those 29 rows. Two surviving clauses have intersection exactly {2,3} and both options meet all nine surviving clauses.

The general theorem characterizes budgeted separation for any finite row domain and any two lists of masks. A suite hitting the old family while missing the new one exists within budget k exactly when, for some new mask b, the differences of all earlier masks with b have a hitting set within k. Implication on suites of size at most the number of earlier masks is already equivalent to every new mask containing an earlier one. This bound follows by selecting one witness per earlier requirement outside a missed mask.

Against earlier wires 21–27 and 30, direct replay finds exactly sixteen inclusion-minimal sufficient pairs and three inclusion-minimal sufficient triples. No single earlier wire suffices. All 550 previously optimal seven-wire suites continue to satisfy wire 31 because the pair (21,27) already implies all 38 masks. The separating minima for individual earlier wires in ascending order are 48,48,48,36,41,33,40,25. Each minimum ranges over every missed minimal new mask. The script checks its returned witness against the original earlier family. Across all subfamilies of the eight earlier wires, 52 is the least budget that reveals every false implication. The eight maximal failing families suffice for this computation because failure is downward closed. Wires (23,26,30) attain the worst case: their only missed minimal mask is the singleton for row 40. Deleting row 40 leaves 48 singleton obligations and six other inclusion-minimal obligations. Four of the latter have pairwise disjoint masks and avoid every forced row, giving an integer lower certificate of 48 + 4 = 52. An independent HiGHS run minimized the sum of 520 binary row variables subject to hitting each old minimal mask and fixing row 40 to zero. The 30-second MIP budget gave status 0 and matching primal and dual values of 52; the returned rows were checked against all original masks. The wire implications, their counts and these separating minima are finite computational results. The Lean checker statements concern finite suites. The gate exclusion was checked by integer replay under the listed budgets.

## Verification

Lean 4.36.0, upstream d89d32263e0c114e19eb1fa2703894ea1d3c8feb. Checked the manifest against the source files. The research lemmas are recorded on separate one-file fork branches. Upstream intake requires the exact posted statement or an eligible cut, so these research statements have no upstream PR.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35BoundedSeparatingSuite; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 2147 constants
Single-file fork commit 5350d62bf46b3d6a69eb0d366d59cd577402a145
ACCEPTED (check): PEqualNP.Research.PlaneCase35WireThirtyOneOptimalSuites; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2159 constants
Single-file fork commit 1ebde57acfe76e78fc2415d6e9f0ed111347d057
group size, passed: [((2, True), 1), ((4, False), 3), ((4, True), 4)]
group size, passed: [((2, True), 6)]
floor histogram [(20, 11)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 41 11 11
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
ranks / sha256 10575 aa335352ef3ebc922cc82e3a2edd88d149c2f3fc67db42e5eca2e15627baea5a
covered / residual / maximal 1574 1011 871
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 219 239
mask / distinct / distinct missing / layouts missing 2 669 169 208
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (19, 33, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2646 331138 3 24 1 25 22 cb22f6399cc50c60a87a91a8f42adabe6f8b1d56cfc32cc9cc2e48ada2a6fb45
survivors with marginal but no common-pool coverage 0
targets / comparisons / distinct / minimal 41 3772 2503 38
wire 31 / minimum / selected rows / forced singletons 30 [2, 4, 6, 7, 10, 11, 13, 14, 15, 17, 18, 23, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51] [4, 6, 7, 10, 11, 13, 14, 15, 17, 18, 23, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51]
residual clauses / all optimal additional rows 9 [2, 3]
irredundant sufficient wire families [[21, 22], [21, 23], [21, 24], [21, 25], [21, 26], [21, 27], [22, 23], [22, 24], [22, 25], [22, 26], [22, 27], [22, 30], [23, 25], [23, 27], [24, 25], [25, 27], [23, 24, 30], [24, 27, 30], [26, 27, 30]]
missing after all eight earlier wires 0
wire / missed clauses / exact separating minimum / witness / missed mask 21 3 48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 59] 0x200000000
wire / missed clauses / exact separating minimum / witness / missed mask 22 3 48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 59] 0x4000000000
wire / missed clauses / exact separating minimum / witness / missed mask 23 4 48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 44, 45, 46, 47, 48, 49, 50, 51, 71] 0x20000000000
wire / missed clauses / exact separating minimum / witness / missed mask 24 8 36 [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 15, 18, 20, 21, 22, 23, 24, 27, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 48, 49, 50, 51, 101] 0x4000
wire / missed clauses / exact separating minimum / witness / missed mask 25 4 41 [1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 59] 0x800
wire / missed clauses / exact separating minimum / witness / missed mask 26 10 33 [2, 3, 5, 6, 7, 9, 10, 11, 16, 18, 21, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 46, 47, 50, 51, 55, 225] 0x10
wire / missed clauses / exact separating minimum / witness / missed mask 27 4 40 [0, 1, 4, 5, 6, 7, 10, 11, 13, 14, 15, 18, 20, 21, 22, 23, 27, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 62, 71, 233] 0x3fc0fe000007bc0fe31f0e78000030c00000bb83fdc0660f00003e180000000000000000002c4e01b0000707877c000039e00000fb0000000079000000100000c
wire / missed clauses / exact separating minimum / witness / missed mask 30 18 25 [0, 5, 7, 10, 11, 13, 15, 17, 21, 22, 28, 30, 31, 33, 35, 36, 38, 39, 41, 42, 43, 46, 47, 50, 51] 0x10
maximal failing family / exact separating minimum / witness [23, 24, 26] 51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 74, 225]
row 40 omitted / mandatory rows / disjoint additional masks 48 ['0x3000000', '0x13500b2800100a800000000080000000000000000000000000180a8000800000000200000000000000000000000000000000000000000000000000000000', '0x40380000000042800c00e0033800000000000078003c0000ffc000000000000000000000000001e00c7c00007801cf00001ff800001e01f800000000000000000', '0xff87ffc3ff5f0034fe380000000000000000003ede1ff001bf0f87fc00d87be005a3fb00000688f90000000000000']
maximal failing family / exact separating minimum / witness [23, 26, 30] 52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 71, 225]
maximal failing family / exact separating minimum / witness [24, 26, 27] 47 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 92, 225, 233]
maximal failing family / exact separating minimum / witness [24, 26, 30] 46 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 101, 225]
maximal failing family / exact separating minimum / witness [25, 26, 30] 46 [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 51, 55, 225]
maximal failing family / exact separating minimum / witness [21, 30] 49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 59]
maximal failing family / exact separating minimum / witness [27, 30] 42 [0, 1, 4, 5, 6, 7, 10, 11, 13, 14, 15, 17, 18, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 62, 71, 233]
maximal failing family / exact separating minimum / witness [22] 48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 59]
least uniform separating budget over all insufficient subfamilies 52
missed / status / objective / dual 0x10000000000 0 52.0 52.0
```

Uncompressed SHA-256 values:

```text
8320745774e9747bf30d73142dd0b95a05c0193787999e8ada0149ce88e715dd  case35-h19-19-30-mask1-grouped-104.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-19-30-mask1-weighted-104.jsonl.gz
94683068bbd39ce648eda4249263abc833e9c4b93cc776a6915cb76042d770f5  case35-h19-19-31-mask1-grouped-105.jsonl.gz
92a043cc6d8c538ca0e2d78d73ed6ba42064ad853ceae5d69d9a88645a17ade7  case35-h19-19-31-mask1-postmask-frontier-104.json.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-19-31-mask1-weighted-105.jsonl.gz
cb22f6399cc50c60a87a91a8f42adabe6f8b1d56cfc32cc9cc2e48ada2a6fb45  case35-h19-19-33-mask1-postmask-frontier-105.json.gz
3f9a613ab05f2ca75588ae92c8163405f0e257bbbe2eeb2114a2527f69b51362  case35-h19-postmask-ranks-104.json.gz
aa335352ef3ebc922cc82e3a2edd88d149c2f3fc67db42e5eca2e15627baea5a  case35-h19-postmask-ranks-105.json.gz
```

Run from the research checkout for the replay. For each checker command use the upstream base above with the corresponding Lean file and expected statement from this checkpoint.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 31 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-31-mask1-postmask-frontier-104.json.gz
h=92a043cc6d8c538ca0e2d78d73ed6ba42064ad853ceae5d69d9a88645a17ade7
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-31-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-105.jsonl.gz" --pair 19 31 --mask 1 >/tmp/disc105
python -u "$p" verify "$f" "$h" "$s-grouped-105.jsonl.gz" --pair 19 31 --mask 1 --output /tmp/left105.gz >/tmp/ver105
h=$(gzip -dc /tmp/left105.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left105.gz "$h" "$s-weighted-105.jsonl.gz" --pair 19 31 --mask 1 >/tmp/wgt105
python -u "$p" verify /tmp/left105.gz "$h" "$s-weighted-105.jsonl.gz" --pair 19 31 --mask 1 --output /tmp/last105.gz >/tmp/end105
if grep -q 'union, maximal 0 0 0 0' /tmp/end105; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-104.json.gz" "3f9a613ab05f2ca75588ae92c8163405f0e257bbbe2eeb2114a2527f69b51362" 105 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --skip-empty --ledger "$s-grouped-105.jsonl.gz" --ledger "$s-weighted-105.jsonl.gz" >/tmp/all105
fi
python research/order3_case35_masked_certificate_cover.py "$f" 92a043cc6d8c538ca0e2d78d73ed6ba42064ad853ceae5d69d9a88645a17ade7 "$s-grouped-105.jsonl.gz" "$s-weighted-105.jsonl.gz" --case 19 31 1
OPENBLAS_NUM_THREADS=1 timeout 300 python research/order3_case35_wire31_separators.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35BoundedSeparatingSuite.lean research/statements/PlaneCase35BoundedSeparatingSuite.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35WireThirtyOneOptimalSuites.lean research/statements/PlaneCase35WireThirtyOneOptimalSuites.txt check
```
