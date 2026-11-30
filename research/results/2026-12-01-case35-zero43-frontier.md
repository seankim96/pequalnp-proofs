# L-meta-2625 · checkpoint 109 · OR of wires 0 and 43

Continues 73d9de0b261716351334d4f2a07e4cc9b8892a03. The public project export at 2026-11-30T21:20:24.962Z listed L-meta-2625 as conjectural. The desk paused new assignments for its submission queue and reported zero leases held by seankim96. No lease was acquired. The fork had 154 branch heads at the start. The author's open upstream PR list was empty. PRs #7762 and #8170 were merged with accepted checks and no outstanding requests.

## Sixth ordinary AND under the fixed third OR

Fix case 35 through OR(39,40), AND(7,41), AND(3,15), OR(12,42), then OR(0,43). The zero mask on the third OR means both operands are unguarded. Exactly 19 ANDs read guard wire 32. The split uses ten ordinary ANDs and at most 19 suffix OR gates. The checkpoint-108 frontier contained 123 independent sixth-AND products and zero dependent products, with 48 maximal representatives. Its uncompressed SHA-256 is 902173539d189a9c7c885a1065f1984bf60e5cc461795330b5825726d4c40d85.

Grouped discovery (four workers, group width four, deterministic integer packing) accepted nine groups of four and split the other three into six pairs. Replaying the 15 certificates on the 52 positive and 468 negative tests eliminates every product. Thirteen certificates force at least 20 suffix ORs and two force at least 21. No products reached weighted MILP discovery. The minimum subcover within the resulting ledger uses 14 certificates. Dropping one-based line 9 leaves all 123 products covered.

The separate direct 63-gate CEGIS query retained the physical prefix through OR(0,43) and allowed at least 19 guard reads. At 180 seconds CaDiCaL timed out, with 59 rows encoded and zero decoded candidates. Verdict **UNKNOWN**. A second direct query seeded all 77 distinct negative rows appearing in the minimum comparison suites below and used 120 seconds with the same gate constraints. Its exact solver verdict appears in the log. These experiments and the conditional exclusion leave the unrestricted 63-gate question open.

## How much does row 9 save?

Each of the 123 targets was compared with 46 donor columns in two output modes. The resulting 11,316 comparisons have 5,804 distinct sets of mismatch rows, of which 67 are inclusion-minimal. Hitting these 67 is equivalent to hitting the original comparisons because each original set contains a minimal one. The Python replay reconstructs the literals from the authenticated frontier and checks them against the Lean source.

The Lean theorem gives both matching bounds, including concrete feasible suites. The minimum is **35** with all 520 rows available and **38** when row 9 is forbidden (zero-based indexing). For the first floor, 35 pairwise disjoint mismatch sets require distinct witnesses. For the second floor, 38 sets intersect pairwise only within row 9. After deleting it their witnesses must again be distinct. Six two-row requirements pair row 9 with rows 12, 16, 28, 37, 40 and 48 respectively. All six of those rows become compulsory when row 9 is removed. Thus row 9 occurs in every feasible suite of size at most 37. These numbers measure test rows for this finite family.

All 29 singleton mismatch masks force their rows in every feasible suite. Removing any one of those rows makes the family infeasible. For each of 490 other rows there is a 35-row optimum avoiding it. Row 9 is the sole remaining case. To classify the optimum suites the replay takes one row from each disjoint set, which is necessary at equality. With row 9 allowed, 127,896 choices reduce to 154 suites, all with 34 positive rows and one negative row. With row 9 forbidden, 10,296 choices reduce to 102 suites (88 with one negative, 14 with two). Replaying these counts and the complete intersection of the optima certifies the single-row deletion classification.

The Pareto-optimal (positive, negative) row counts are (37,0) and (34,1) with the full row set, and (37,1) and (36,2) with row 9 forbidden. For the minimum positive spend with arbitrary negatives, only all-positive requirements remain. For the positive-only optimum, project each requirement to its positive part and solve the resulting finite hitting-set problem. A zero projected requirement certifies infeasibility when row 9 is forbidden. These bounds, the minimum total sizes and the displayed suites certify both tradeoffs. Counting, projection and reconstruction of the circuit-derived data were performed by the integer replay. The two total minima for the resulting mask family were formally checked in Lean.

Exactly 41 of the original comparisons suffice to certify both minima simultaneously. In the minimal-mask family all 29 singleton requirements are necessary: removing one permits its row to be deleted from an otherwise optimal 35-row suite. The replay provides two packings using a union of 12 residual masks. Together with the singleton requirements they give lower bounds of 35 and 38. To show fewer residual masks cannot work, it records 38 small alternate suites, each with at most five extra rows, or at most eight when row 9 is forbidden. Every sufficient subfamily must contain a mask failed by each alternate suite. An exact hitting-set recursion on these 38 obligations requires at least 12 residual masks. For arbitrary physical comparisons, replace each selected mismatch mask by a contained inclusion-minimal mask. This preserves both lower bounds while both full-family optimal suites remain feasible in their respective regimes. Thus larger masks cannot improve on 41. Discovery used a binary master MILP with ten seconds per iteration and exact bounded hitting-set searches for counterexamples. It converged on iteration 17. This joint minimum is an integer replay result.

Independent binary HiGHS hitting-set and disjoint-packing discovery used 30 seconds per model, both with and without row 9. The cover objectives and dual bounds agreed at 35 and 38 respectively. The Lean proof only uses the extracted integer witnesses. The row-9-deleted packing refers back to original masks and checks their intersections before deletion.

## Checker and restart

Pinned Lean 4.36.0, upstream 0de7d72609b6f1083894b5209f182ed37ddb6025. The checker accepted the auxiliary statement and the manifest source hashes were independently verified. One-file fork commit 2f3e3a801ebe50873e280325ee51920223a08f92. There was no matching open desk proof or eligible reduction for upstream submission.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35ZeroFortyThreeRowSensitivity; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2156 constants
PlaneCase35ZeroFortyThreeRowSensitivity 95 verified source hashes
group size, passed: [((4, False), 3), ((4, True), 9)]
group size, passed: [((2, True), 6)]
floor histogram [(20, 13), (21, 2)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 123 15 14
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(0,43) with at least 19 ANDs reading wire 32: UNKNOWN, 131 encoded rows, 0 decoded candidates
targets / donors / comparisons / distinct / minimal 123 46 11316 5804 67
joint minimum comparison support / singleton masks / residual masks / witnesses 41 29 12 38
one minimum residual support (indices within the residual list) [0, 1, 4, 5, 6, 10, 13, 14, 16, 20, 24, 27]
forbidden / lower bound / equality candidates / optimum suites [] 35 127896 154
negative row count distribution [(1, 154)]
rows shared by every optimum [1, 4, 5, 6, 7, 9, 13, 14, 15, 17, 18, 20, 21, 22, 23, 27, 30, 31, 32, 33, 34, 38, 39, 41, 42, 46, 47, 49, 50, 51]
minimum positive rows with all negative rows available 34
minimum positive-only suite 37 [0, 1, 2, 4, 5, 6, 7, 9, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 27, 28, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 46, 47, 48, 49, 50, 51]
optimum example (positive, negative) [0, 1, 4, 5, 6, 7, 9, 13, 14, 15, 17, 18, 20, 21, 22, 23, 27, 28, 30, 31, 32, 33, 34, 38, 39, 40, 41, 42, 46, 47, 48, 49, 50, 51] [74]
forbidden / lower bound / equality candidates / optimum suites [9] 38 10296 102
negative row count distribution [(1, 88), (2, 14)]
rows shared by every optimum [1, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 27, 28, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 46, 47, 48, 49, 50, 51]
minimum positive rows with all negative rows available 36
positive-only suite infeasible: a mask has no positive row
optimum example (positive, negative) [0, 1, 2, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 27, 28, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 46, 47, 48, 49, 50, 51] [60]
optimum example (positive, negative) [1, 2, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 27, 28, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 46, 47, 48, 49, 50, 51] [68, 217]
single-row deletion: infeasible / rises to 38 / stays 35 29 1 490
ranks / sha256 10621 58ea469be2cb47058346d8edb3aa438a05aba6885659bb3e6026b5958975fa7a
covered / residual / maximal 1585 1000 867
mask / distinct / distinct missing / layouts missing 0 969 822 825
mask / distinct / distinct missing / layouts missing 1 897 216 236
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (1, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2646 331397 106 157 26 182 60 3ebf2215170af4ca1ccfde1649a436a3fddfafaf7e482ad7d1e8328f715276c6
survivors with marginal but no common-pool coverage 0
```

Resume at (1,43,0). There are 157 independent sixth-AND candidates and 26 dependent candidates. One is shared, leaving 182 distinct candidates and 60 maximal representatives. Preserve both source families when replaying this case. The final next-case line and SHA-256 identify the next input frontier. Archive digests use uncompressed bytes.

```text
5cc76877fcf6339765d9ff11d8cc4bbd060c4f0d6c44547dc37226e4d574c689  case35-h19-0-43-mask0-grouped-109.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-0-43-mask0-weighted-109.jsonl.gz
3ebf2215170af4ca1ccfde1649a436a3fddfafaf7e482ad7d1e8328f715276c6  case35-h19-1-43-mask0-postmask-frontier-109.json.gz
58ea469be2cb47058346d8edb3aa438a05aba6885659bb3e6026b5958975fa7a  case35-h19-postmask-ranks-109.json.gz
```

Reproduce from the research checkout with CADICAL pointing to the pinned binary. Run the final checker against the upstream base with the matching Lean file and expected statement.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 0 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit109.txt --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 0 43 --all-positives --negative-seed 22 --negative-seed 24 --negative-seed 35 --negative-seed 60 --negative-seed 62 --negative-seed 63 --negative-seed 64 --negative-seed 65 --negative-seed 67 --negative-seed 68 --negative-seed 71 --negative-seed 74 --negative-seed 80 --negative-seed 82 --negative-seed 83 --negative-seed 85 --negative-seed 89 --negative-seed 90 --negative-seed 91 --negative-seed 96 --negative-seed 99 --negative-seed 101 --negative-seed 102 --negative-seed 103 --negative-seed 107 --negative-seed 108 --negative-seed 109 --negative-seed 110 --negative-seed 113 --negative-seed 116 --negative-seed 118 --negative-seed 119 --negative-seed 127 --negative-seed 129 --negative-seed 131 --negative-seed 132 --negative-seed 133 --negative-seed 134 --negative-seed 141 --negative-seed 142 --negative-seed 146 --negative-seed 148 --negative-seed 149 --negative-seed 150 --negative-seed 151 --negative-seed 152 --negative-seed 154 --negative-seed 155 --negative-seed 156 --negative-seed 157 --negative-seed 161 --negative-seed 162 --negative-seed 163 --negative-seed 164 --negative-seed 181 --negative-seed 264 --negative-seed 266 --negative-seed 268 --negative-seed 269 --negative-seed 271 --negative-seed 283 --negative-seed 288 --negative-seed 292 --negative-seed 294 --negative-seed 296 --negative-seed 297 --negative-seed 300 --negative-seed 302 --negative-seed 309 --negative-seed 311 --negative-seed 313 --negative-seed 314 --negative-seed 319 --negative-seed 353 --negative-seed 419 --negative-seed 424 --negative-seed 425 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 120 --witness /tmp/circuit-seeded109.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-0-43-mask0-postmask-frontier-108.json.gz
h=902173539d189a9c7c885a1065f1984bf60e5cc461795330b5825726d4c40d85
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-0-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-109.jsonl.gz" --pair 0 43 --mask 0 >/tmp/disc109
python -u "$p" verify "$f" "$h" "$s-grouped-109.jsonl.gz" --pair 0 43 --mask 0 --output /tmp/left109.gz >/tmp/ver109
h=$(gzip -dc /tmp/left109.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left109.gz "$h" "$s-weighted-109.jsonl.gz" --pair 0 43 --mask 0 >/tmp/wgt109
python -u "$p" verify /tmp/left109.gz "$h" "$s-weighted-109.jsonl.gz" --pair 0 43 --mask 0 --output /tmp/last109.gz >/tmp/end109
if grep -q 'union, maximal 0 0 0 0' /tmp/end109; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-108.json.gz" "e92bc6610cd49cc9457bba6df945952c0c8fc7016bd9c0a98dbede7a5cca4e0e" 109 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --skip-empty --ledger "$s-grouped-109.jsonl.gz" --ledger "$s-weighted-109.jsonl.gz" >/tmp/all109
fi
python research/order3_case35_masked_certificate_cover.py "$f" 902173539d189a9c7c885a1065f1984bf60e5cc461795330b5825726d4c40d85 "$s-grouped-109.jsonl.gz" "$s-weighted-109.jsonl.gz" --case 0 43 0
OPENBLAS_NUM_THREADS=1 python research/order3_case35_zero43_row_sensitivity.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35ZeroFortyThreeRowSensitivity.lean research/statements/PlaneCase35ZeroFortyThreeRowSensitivity.txt check
```
