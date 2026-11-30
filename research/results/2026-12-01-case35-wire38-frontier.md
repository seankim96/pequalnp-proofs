# L-meta-2625 · checkpoint 108 · guarded wire 38

Continues 1cc3cc455c7efeb8ceffebe0a87f2511411307ff. At 2026-11-30T20:28:26.992Z the public export still listed L-meta-2625 as conjectural. The desk paused new assignments to process its submission queue and reported zero leases held by seankim96. No lease was acquired. Inspected 153 fork heads and the empty upstream open-PR list for seankim96. PRs #7762 and #8170 were merged and accepted with no outstanding changes.

## Restricted third OR

The column (19,38,1) is wire 38 OR (wire 19 AND guard wire 32). Under exactly 19 guard-reading ANDs, 10 ordinary ANDs and at most 19 suffix ORs, checkpoint 107 left 24 independent candidates for the sixth ordinary AND, no dependent products, and 16 maximal representatives. We authenticated the starting frontier by its uncompressed SHA-256, 57c13c6e51fec92fff9705650d87f104448aba3dbe78da20b4e22e22a10243d5. Grouped discovery used four workers, initially four representatives per batch, splitting unsuccessful batches. Four certificates give suffix floor 20, two give floor 21. Integer replay covers all 24 products on the 52 positive and 468 negative tests. No weighted MILP was necessary. The minimum subcover of the resulting ledger and cumulative coverage are recorded below.

A direct 63-gate CaDiCaL CEGIS run retained the prefix ending AND(19,32), OR(38,45) and allowed at least 19 guard reads. The 180-second budget expired with 59 rows encoded and no decoded candidate. Verdict UNKNOWN. The unrestricted 63-gate lower bound remains open.

## Unique minimum suite and exact target selection

The 24 target columns, 46 donors and two output modes give 2,208 comparisons, 1,448 distinct mismatch masks and 35 masks minimal under inclusion. A row suite must hit every such mask. Fifteen singleton masks each force a row. The remaining 20 avoid those rows and their common intersection consists of row 48. Therefore every feasible suite of at most 16 rows is identical: the 15 forced rows and row 48. The Lean statement proves the equivalence and the exact size, including feasibility. The Python replay reconstructs the 35 literals from the authenticated frontier. The minimum is a test-suite size for this family. The unrestricted existence question for a circuit of at most 63 gates remains unresolved.

Eighteen physical comparisons suffice to force this unique optimum. Among minimal-mask subfamilies every singleton is necessary, since removing its row from the optimum hits all remaining masks. No residual pair has intersection exactly row 48. Exactly 125 triples do. This gives a lower bound of 18 for arbitrary physical subfamilies as well: replace each retained mask by an inclusion-minimal one inside it. Constraints become stronger while the original optimum is still feasible. When row 48 is forbidden, the minimum rises to 17. There are 280 such minimum suites and each uses one negative row.

Exactly 15 of the 24 targets are needed to preserve the unique optimum. The replay exhibits 15 alternate 16-row suites differing from the optimum by one swap. The sets of targets they fail are disjoint and nonempty. Ten targets are therefore mandatory, and at least one target is needed from each of five further groups. All 64 minimum selections (one per group plus the ten mandatory targets) suffice. For each selection, exclude each optimum row in turn and recursively search all possible hitting sets up to size 16. The recursion branches on a shortest surviving mask and prunes by a disjoint-mask lower bound. A distinct suite of size at most 16 necessarily omits some optimum row, so this exhausts the alternatives. By monotonicity, the 15 target requirements below characterize all target subsets that preserve the unique optimum. Only one minimum selection also preserves **every feasible suite**. For that stronger property each minimal mask needs a retained generator, otherwise its complement is a distinguishing suite.

HiGHS used a 30-second time limit per full-family binary cover and packing model. The minimum cover had matching primal and dual objective 16. A 16-mask disjoint packing was replayed. For target selection, a separate exploratory binary master model used 15 seconds and a row-feasibility model used 20 seconds. Both terminated on the first iteration. The retained target-selection audit uses exact enumeration and integer bit operations.

## Checks and restart

Upstream f71d1abc2469647662818687ff29d9d92e87cb83, pinned Lean 4.36.0. The checker accepted the auxiliary expected statement, with source hashes verified. The one-file fork commit is 5e684220826e0054aa6ce56dab14594f294fb51f. No matching open desk proof or reduction was available for upstream submission.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35WireThirtyEightUniqueSuite; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2156 constants
PlaneCase35WireThirtyEightUniqueSuite 95 verified source hashes
floor histogram [(20, 4), (21, 2)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 24 6 6
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6]
targets / physical comparisons / distinct masks / minimal masks 24 2208 1448 35
forced rows [6, 7, 13, 21, 28, 30, 31, 32, 33, 35, 36, 42, 43, 46, 47] unique extension 48
minimum comparisons forcing the unique optimum / minimal-mask certificates 18 125
first triple: zero-based minimal-mask indices [15, 20, 30]
target index / donor index / guarded flag [(16, 12, 0), (16, 44, 0), (17, 44, 0)]
target index / donor index / guarded flag [(22, 20, 0), (23, 20, 0)]
target index / donor index / guarded flag [(23, 41, 0)]
minimum rows avoiding 48 / suites / by negative-row count 17 280 [(1, 280)]
minimum targets preserving every suite / number of cores 15 1
first target core: unsigned-mask order [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 18, 19, 20, 23]
minimum targets preserving the unique optimum / candidate families / valid families 15 64 64
disjoint target requirements [[0], [1], [2], [3], [7], [8], [9], [10], [11], [12], [14, 16], [5, 18], [13, 19], [6, 20], [4, 21, 22, 23]]
ranks / sha256 10606 e92bc6610cd49cc9457bba6df945952c0c8fc7016bd9c0a98dbede7a5cca4e0e
covered / residual / maximal 1583 1002 868
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 216 236
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (0, 43, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2646 331361 0 123 0 123 48 902173539d189a9c7c885a1065f1984bf60e5cc461795330b5825726d4c40d85
survivors with marginal but no common-pool coverage 0
```

The next unsettled column and its frontier hash are in the final lines above. Uncompressed SHA-256 digests follow.

```text
902173539d189a9c7c885a1065f1984bf60e5cc461795330b5825726d4c40d85  case35-h19-0-43-mask0-postmask-frontier-108.json.gz
c41022717ee63b0330a3e769ea03965b4af05560fe72f5f061ed475f929091bc  case35-h19-19-38-mask1-grouped-108.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-19-38-mask1-weighted-108.jsonl.gz
e92bc6610cd49cc9457bba6df945952c0c8fc7016bd9c0a98dbede7a5cca4e0e  case35-h19-postmask-ranks-108.json.gz
```

Run from the research checkout. CADICAL denotes the binary in the pinned toolchain. For the checker use the upstream base with the matching Lean file and expected statement.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 38 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit108.txt --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-38-mask1-postmask-frontier-107.json.gz
h=57c13c6e51fec92fff9705650d87f104448aba3dbe78da20b4e22e22a10243d5
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-38-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-108.jsonl.gz" --pair 19 38 --mask 1 >/tmp/disc108
python -u "$p" verify "$f" "$h" "$s-grouped-108.jsonl.gz" --pair 19 38 --mask 1 --output /tmp/left108.gz >/tmp/ver108
h=$(gzip -dc /tmp/left108.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left108.gz "$h" "$s-weighted-108.jsonl.gz" --pair 19 38 --mask 1 >/tmp/wgt108
python -u "$p" verify /tmp/left108.gz "$h" "$s-weighted-108.jsonl.gz" --pair 19 38 --mask 1 --output /tmp/last108.gz >/tmp/end108
if grep -q 'union, maximal 0 0 0 0' /tmp/end108; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-107.json.gz" "afe6bd0545982bf2dbd19630c7cb01d300f9527b9d29854888da5ad4964068e9" 108 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --skip-empty --ledger "$s-grouped-108.jsonl.gz" --ledger "$s-weighted-108.jsonl.gz" >/tmp/all108
fi
python research/order3_case35_masked_certificate_cover.py "$f" 57c13c6e51fec92fff9705650d87f104448aba3dbe78da20b4e22e22a10243d5 "$s-grouped-108.jsonl.gz" "$s-weighted-108.jsonl.gz" --case 19 38 1
OPENBLAS_NUM_THREADS=1 python research/order3_case35_wire38_unique_suite.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35WireThirtyEightUniqueSuite.lean research/statements/PlaneCase35WireThirtyEightUniqueSuite.txt check
```
