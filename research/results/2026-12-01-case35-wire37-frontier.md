# L-meta-2625 · checkpoint 107 · guarded wire 37

Continues db7c9a8addeebe6a386774f28384dbe5b9bab4b6. The project export at 2026-11-30T19:26:07.962Z listed the unrestricted target as conjectural. The assignment desk returned `not_open` / `set_aside`. No lease was held. The fork had 151 branch heads before this session. The author's open upstream PR search was empty. PRs #7762 and #8170 were already merged.

## Fixed gate budgets

Case 35, third OR (19,37,1), computes wire 37 OR (wire 19 AND guard wire 32). The case assumes exactly 19 guard-reading AND gates, 10 ordinary AND gates and at most 19 suffix OR gates. Checkpoint 106 supplied 40 independent products and zero dependent products, with 29 representatives maximal in the supply order. The replay authenticated the input frontier against SHA-256 60136beadcaa1e2924b03d19543fd3434470beb20aba255d4ac898e56b3fb35f. Grouped discovery tried batches of up to four maximal representatives and split unsuccessful batches. Fifteen integer certificates exclude all 40 products on the 52 positive and 468 negative rows. Eleven give a suffix OR floor of 20 and four give a floor of 21. No product remained for weighted MILP discovery.

The separate direct synthesis run retained the physical prefix ending AND(19,32), OR(37,45), allowed at least 19 guard reads, and assigned CaDiCaL 180 seconds. With 59 rows encoded it timed out with zero decoded candidates. Verdict **UNKNOWN**. A second run tests the stricter slice with at least 20 guard reads, keeping the original negative seeds and adding negative seed 213 (global row 265, used by the fractional certificate below). Its budget was 270 seconds. The exact solver response appears below. The unrestricted 63-gate question remains open.

## Minimum number of test rows

There are 40 targets and 46 donor wires with two output modes. The 3,680 comparisons yield 2,440 distinct mismatch masks. Every mask contains at least one of the 56 inclusion-minimal ones. A test suite hits all comparisons exactly when it hits those 56 masks. The Python replay reconstructs the masks from the authenticated frontier and checks every literal against the Lean statement.

Twenty-eight singleton masks force 28 distinct rows. The other 28 masks avoid every forced row. They intersect pairwise, but the masks at indices 28, 49 and 50 have empty common intersection. Hence at least two more rows are required. Lean verifies both the resulting floor and a 30-row witness. A separate binary HiGHS run (30 seconds per model) returned matching primal and dual hitting-set objectives of 30 and a disjoint packing of size 29. A packing cannot use two residual minimal masks. Replacing each nonminimal mask of a packing by any minimal mask inside it also preserves disjointness.

The fractional hitting-set optimum is 59/2. Give each forced row weight one and each of rows 25, 40 and 265 weight one half. Every residual mask contains at least two of those three rows. In the dual put weight one on each singleton and one half on each of the three masks with empty intersection. The load on every row is at most one. These matching rational certificates are replayed using integer bit operations.

Every optimal fractional suite assigns total mass exactly one half to each of the three pairwise intersections of the critical masks. Indeed, their three coverage demands sum to at least three, and every residual row contributes at most twice its weight. Equality at total residual weight 3/2 forces every positive-weight residual row into a pairwise intersection and makes all three demands tight. The intersections are disjoint and their three mass equations give one half each. The smallest possible support of an optimal fractional suite is therefore 31 rows (28 forced plus three). Among the 16 × 17 × 114 choices of one row per pairwise intersection, exactly 22 give half weight to at least two rows of each residual mask.

## Small certificates and all optimal suites

The smallest number of physical comparisons that can enforce a 30-row floor is **31**. The 28 singletons together with the three masks above suffice. A family of fewer than 30 nonempty masks is hit by choosing one row per mask. Any 30 physical masks contain an intersecting pair because their packing number is at most 29. One row shared by that pair saves a row. The second Lean file proves the general equivalence between a repeated row across two masks and the existence of a hitting set smaller than the size of a nonempty-mask family. The application to the authenticated frontier also uses the finite mask replay.

Among subfamilies of the 56 minimal masks, the 31-mask certificate is unique. Omitting a singleton permits a suite of at most 29 by retaining the other 27 forced rows and the same two residual witnesses. With all 28 singletons present, a triple of residual masks needs two rows exactly when its common intersection is empty. Exhaustive enumeration finds exactly one such triple. Duplicate or larger physical masks are outside this uniqueness statement.

Exactly 280 suites realize the 30-row optimum. After fixing the 28 singleton rows there are two positive-only completions, (24,40) and (25,40), and 278 mixed completions. Their positive anchors 24, 25 and 40 have respectively 19, 34 and 225 admissible negative partners. All row indices are zero-based, with positives 0–51. The replay independently cross-checks direct two-row enumeration by intersecting the residual masks missed by each possible anchor.

Exactly 28 of the 40 targets suffice to preserve all feasible row suites. Missing any minimal mask permits its complement as a suite which used to fail. Twenty-seven targets are unique providers of some minimal mask. The two unsatisfied provider clauses after taking all 27 are {24,29} and {29,30}. Target 29 is their sole common element. The replay lists the unique minimum core in unsigned target-mask order and the physical generators of the three critical masks.

## Verification and restart

Pinned Lean 4.36.0, upstream 46978f2574af3e7e3588ddde1af13f0e13651d3a. Both one-file commits use that upstream base. The project checker accepted each auxiliary statement against the corresponding expected type. The desk had no posted target or eligible residual-goal cut matching these artifacts. The two one-file fork commits are 5b55db13d73a5c3494064bc17b705d095018b527 (finite minimum) and fb97df9ed420960b3411d3ceb52ea9fd209b6d49 (general intersection lemma).

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35WireThirtySevenProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2156 constants
PlaneCase35WireThirtySevenProfileMinimum 95 verified source hashes
ACCEPTED (check): PEqualNP.Research.PlaneClauseCountTightness; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2149 constants
PlaneClauseCountTightness 95 verified source hashes
group size, passed: [((1, True), 1), ((4, False), 7)]
group size, passed: [((2, True), 14)]
floor histogram [(20, 11), (21, 4)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 40 15 15
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(37,45) with at least 20 ANDs reading wire 32: UNKNOWN, 60 encoded rows, 0 decoded candidates
targets / comparisons / distinct / minimal 40 3680 2440 56
integer packing / fractional optimum / integer cover 29 59/2 30
smallest comparison support / minimal-mask supports 31 1
first empty-intersection triple (zero-based minimal-mask indices) [28, 49, 50]
minimal-mask index / (target, donor, guarded) 28 [(1, 14, 1)]
minimal-mask index / (target, donor, guarded) 49 [(9, 39, 0), (10, 39, 0)]
minimal-mask index / (target, donor, guarded) 50 [(0, 26, 0), (11, 26, 0)]
target core preserving all suites: forced indices / remaining choices [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 18, 20, 21, 26, 27, 28, 31, 32, 33, 34, 35, 36, 39] [[24, 29], [29, 30]]
unique minimum target core (sorted unsigned target indices) [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 18, 20, 21, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 39]
pairwise intersection sizes / sparsest fractional supports [16, 17, 114] 22
optimal suites / optional rows in union 280 248
optimal suites by negative-row count [(0, 2), (1, 278)]
positive anchor / admissible positive and negative partners [(24, 1, 19), (25, 1, 34), (40, 2, 225)]
first optimal suite [4, 5, 6, 7, 10, 11, 12, 13, 15, 17, 18, 20, 21, 23, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 40, 46, 47, 49, 50, 51]
ranks / sha256 10600 afe6bd0545982bf2dbd19630c7cb01d300f9527b9d29854888da5ad4964068e9
covered / residual / maximal 1580 1005 869
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 217 237
mask / distinct / distinct missing / layouts missing 2 669 165 204
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (19, 38, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2647 331383 0 24 0 24 16 57c13c6e51fec92fff9705650d87f104448aba3dbe78da20b4e22e22a10243d5
survivors with marginal but no common-pool coverage 0
```

The final `next / down-set` line gives the resume case. Archive digests below use uncompressed bytes.

```text
f7c8c31e22c6055ec5f96e205c67161a68c18fe5efd1fce217e3cd9123ee1330  case35-h19-19-37-mask1-grouped-107.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-19-37-mask1-weighted-107.jsonl.gz
57c13c6e51fec92fff9705650d87f104448aba3dbe78da20b4e22e22a10243d5  case35-h19-19-38-mask1-postmask-frontier-107.json.gz
afe6bd0545982bf2dbd19630c7cb01d300f9527b9d29854888da5ad4964068e9  case35-h19-postmask-ranks-107.json.gz
```

Run the following from the research checkout with CADICAL pointing to the pinned binary. For the two checker commands use the upstream checkout with each Lean file and the corresponding expected statement.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 37 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 37 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --negative-seed 213 --min-guard-reads 20 --seconds 270 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-37-mask1-postmask-frontier-106.json.gz
h=60136beadcaa1e2924b03d19543fd3434470beb20aba255d4ac898e56b3fb35f
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-37-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-107.jsonl.gz" --pair 19 37 --mask 1 >/tmp/disc107
python -u "$p" verify "$f" "$h" "$s-grouped-107.jsonl.gz" --pair 19 37 --mask 1 --output /tmp/left107.gz >/tmp/ver107
h=$(gzip -dc /tmp/left107.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left107.gz "$h" "$s-weighted-107.jsonl.gz" --pair 19 37 --mask 1 >/tmp/wgt107
python -u "$p" verify /tmp/left107.gz "$h" "$s-weighted-107.jsonl.gz" --pair 19 37 --mask 1 --output /tmp/last107.gz >/tmp/end107
if grep -q 'union, maximal 0 0 0 0' /tmp/end107; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-106.json.gz" "ccb558acf252409bc2672299a2fc8a6e0d97216bd472eb2f075a590af39c7a58" 107 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --skip-empty --ledger "$s-grouped-107.jsonl.gz" --ledger "$s-weighted-107.jsonl.gz" >/tmp/all107
fi
python research/order3_case35_masked_certificate_cover.py "$f" 60136beadcaa1e2924b03d19543fd3434470beb20aba255d4ac898e56b3fb35f "$s-grouped-107.jsonl.gz" "$s-weighted-107.jsonl.gz" --case 19 37 1
python research/order3_case35_wire37_certificates.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35WireThirtySevenProfileMinimum.lean research/statements/PlaneCase35WireThirtySevenProfileMinimum.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneClauseCountTightness.lean research/statements/PlaneClauseCountTightness.txt check
```
