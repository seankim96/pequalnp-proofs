# Checkpoint 129 · L-meta-2625 · OR(13,43), mask 0

Parent e5cd74dbdbaa6664ce61615d5c2786bc98e2a74d. Public export at 2026-12-01T17:28:19.500Z still lists the conjecture as open. Reviewed the fork's 174 branch heads, including prepared one-file branches. No open PR by seankim96; #7762 and #8170 are merged, with ACCEPTED feedback and no outstanding requests. This auxiliary branch is not a posted unit or a desk-offered cut. No lease was taken, renewed or released, and no upstream PR was opened. Checked one-file fork commit 189e52b178302b1fe75c8121ff04228b27fbe4d1.

## Fixed circuit and result

Continue the inherited case-35 history with third OR(13,43), both inputs unmasked. Exactly 19 AND gates read guard wire 32, ten AND gates are ordinary, and at most 19 suffix OR gates are available. Parent frontier for the sixth ordinary AND: 254 independent products and 22 dependent products, six in both lists, hence 270 distinct, with 119 maximal representatives. All products have signed joint coverage by a pool whose integer certificate replays to floor at least 20. This closes the restricted branch by the inherited reduction. A second search relaxing the guard-read count to at least 19 used a 180-second CaDiCaL budget. Its outcome is recorded verbatim below. The unrestricted 63-gate question remains open.

## Lean result

The statement quantifies over every list drawn from the recorded catalog of preload pairs. A pool must supply the anchor and the candidate using the signed dominance test on 52 positive rows and 468 negative rows. Lean proves that a cover of all 270 products requires at least 47 list entries, and that the exhibited list of 47 entries suffices. The lower bound counts pools, not gates. Each of the 47 selected records has a private product: every catalog record supplying that product is equal to that selected record. The kernel checks these private incidences as well as coverage and distinctness. Consequently every covering list contains every chosen record, even if duplicates are allowed. This proves uniqueness of the minimum set of records within this catalog. The separate integer replay establishes the OR-cost floors for the input pools.

Budget: 600s combined for grouped search, replay and weighted fallback if required, width 4 and four workers. The weighted search had 12 seconds per MILP objective. The last dependent product, 0x10001204, required the additional integer-replayed floor-20 witness. A preliminary packing MILP had a 30-second budget. The final theorem uses private products and no optimization result as a premise. Checker: pinned Lean 4.36.0 and tools/check-lean.mjs. Checked on 28164b458838a782a295f813b2160036f737cbe7; compared checker, definitions, manifest and toolchain with upstream 3291d46b6eff1b296d39e4a311bcbcffb6e51471. Verdict: ACCEPTED (check): PEqualNP.Research.PlaneCase35Thirteen43ForcedCover; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 2157 constants.

```text
group size, passed: [((3, False), 1), ((4, False), 15), ((4, True), 14)]
group size, passed: [((1, True), 1), ((2, False), 7), ((2, True), 24)]
group size, passed: [((1, False), 1), ((1, True), 13)]
floor histogram [(20, 26), (21, 26)]
independent, dependent, union, maximal 0 1 1 1 d8bf955b953418aa614a5bd7f70aeec3a0ef0f15650047a96fdfd8d1113d5a47
0x10001204 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
targets, catalog size, forced lower bound, cover upper bound 270 53 47 47
strongest recorded floors and number of products [(20, 154), (21, 116)]
forced catalog records from private products 47
weighted private product 0x10001204 independent False dependent True
PlaneCase35Thirteen43ForcedCover 95 verified source hashes
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(13,43) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-13-43-mask0-grouped-129.jsonl.gz [(20, 26), (21, 26)]
case35-h19-13-43-mask0-weighted-129.jsonl.gz [(20, 1)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (13, 43, 0) 2650 332221 0 0 0
ranks / sha256 11637 23bdbf04e42a890e0cb0da1281d84413be21301575568a82da307082acf232a7
covered / residual / maximal 1625 960 847
mask / distinct / distinct missing / layouts missing 0 969 782 785
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (13, 44, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2719 343562 657 471 211 682 265 fa657d62f0f88d1df115e0e0a4b2d5f44e8fddadb818863e2b160897fb585e5e
survivors with marginal but no common-pool coverage 0
```

## Reproduce from the research branch

The complete census command below can replay every historical branch. The incremental run authenticated the previous rank archive, aggregate and successor before extending it.

```bash
timeout 600 bash <<'GROUPED'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-13-43-mask0-postmask-frontier-128.json.gz
h=3071fa568f3593a925121c7d20425f27b7c6305cdc7571eb378dbf3d0e8a2bd7
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-13-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-129.jsonl.gz" --pair 13 43 --mask 0 >/tmp/disc129
python -u "$p" verify "$f" "$h" "$s-grouped-129.jsonl.gz" --pair 13 43 --mask 0 --output /tmp/left129.gz >/tmp/ver129
h=$(gzip -dc /tmp/left129.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left129.gz "$h" "$s-weighted-129.jsonl.gz" --pair 13 43 --mask 0 >/tmp/wgt129
python -u "$p" verify /tmp/left129.gz "$h" "$s-weighted-129.jsonl.gz" --pair 13 43 --mask 0 --output /tmp/last129.gz >/tmp/end129
GROUPED
OPENBLAS_NUM_THREADS=1 python research/order3_case35_thirteen43_forced_cover.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Thirteen43ForcedCover.lean research/statements/PlaneCase35Thirteen43ForcedCover.txt check
set -eu
r=research/results
s=$r/case35-h19-13-43-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-128.json.gz" "169d7cb7859568d3e25d1aa6010aaae4fcaaf3d0b932fb5993339d0d08fa41fc" 129 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --skip-empty --ledger "$s-grouped-129.jsonl.gz" --ledger "$s-weighted-129.jsonl.gz" >/tmp/all129
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 13 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit129.txt --solver "$CADICAL"
```

Uncompressed SHA-256

```text
040aa2af506404eb404117320d543cda8ba9b570468461dc349cffa476927252  case35-h19-13-43-mask0-grouped-129.jsonl.gz
b2fa1833fe5b657c3b0ca868e640ad1687fdd777c0ab304f4ed7352bb2953603  case35-h19-13-43-mask0-weighted-129.jsonl.gz
fa657d62f0f88d1df115e0e0a4b2d5f44e8fddadb818863e2b160897fb585e5e  case35-h19-13-44-mask0-postmask-frontier-129.json.gz
23bdbf04e42a890e0cb0da1281d84413be21301575568a82da307082acf232a7  case35-h19-postmask-ranks-129.json.gz
```
