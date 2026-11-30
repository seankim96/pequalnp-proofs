# L-meta-2625 · checkpoint 104 · wire 30

December 1, 2026 KST. Resumed from 9e294bcfdc9f95ccd8240b71f6748eabd0f6483d. The desk reported not_open / set_aside and the public export at 2026-11-30T16:21:24Z listed the claim as conjectural. No lease obtained or changed. Both #7762 and #8170 were accepted and merged, and seankim96 had no open upstream PR. Checked 147 fork branch heads.

## Case 35, third OR (19,30,1)

Wire 30 OR (wire 19 AND guard wire 32). Under exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 suffix ORs, all 33 distinct candidate products (25 maximal) were excluded by integer certificate replay on 52 positive and 468 negative rows. All 13 certificate pools were necessary within the recorded ledger. Ten certified floor 20 and three floor 21. No survivors reached weighted discovery. Wider direct synthesis with at least 19 guard reads, a fixed physical prefix and a 180-second CaDiCaL budget returned UNKNOWN, 59 encoded rows and zero decoded candidates. The unrestricted 63-gate problem remains open.

## Minimum row count

The standalone theorem PlaneCase35MaskThirtyProfileMinimum on the one-file fork commit 5fcbe85b0c44e2c5741a523a69ab32bd9f15b5fe received ACCEPTED (check) from the pinned Lean 4.36.0 project checker, which kernel-rechecked 2153 constants. It proves attainability and the universal lower bound of 25 for the 51 literal inclusion-minimal mismatch masks. The input comprised 3,036 comparisons (33 targets × 46 donors × two modes), giving 2,044 distinct masks. HiGHS reached matching primal and dual objective 25 within a 60-second limit. Independent enumeration found two optimal suites, each consisting of rows 5,7,10,11,13,15,17,21,22,28,30,31,33,35,36,38,39,41,42,43,46,47,50,51 plus either row 0 or row 1. The larger theorem also classifying suites timed out at eight million Lean heartbeats.

Numerical mask inclusion showed 16 of the 21 pairs from wires 21–27 imply every wire-30 requirement, including (21,27), while no single wire does so. Adding wire 30 therefore leaves all 550 previously optimal seven-branch suites feasible. A draft pair-implication theorem compiled, but no final checker verdict was obtained before loss of the execution environment. No checked contribution is claimed for that draft.

Of the 33 physical targets, there is a unique smallest subset preserving all feasible row suites. Its 24 zero-based ascending target indices are 0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,23,24,25,27,28,29,32. Every index except 25 is the only supplier of some minimal mask. Testing all one-target completions leaves only 25. Necessity follows because the complement of any missing minimal mask hits every retained mask.

## Resume

The cumulative census replay covered 1,571 of 2,585 distinct third columns. The next case is (19,31,1), with 41 independent, zero dependent, 41 distinct and 30 maximal products. Expected uncompressed next-frontier SHA-256 is 92a043cc6d8c538ca0e2d78d73ed6ba42064ad853ceae5d69d9a88645a17ade7. The local run produced the ledgers, ranks and next frontier, but disconnected before their upload. Checkpoint 105 regenerated and archived them using the commands below and verified the next-frontier digest. CADICAL is the binary from the pinned Lean release.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 30 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-19-30-mask1-postmask-frontier-103.json.gz
h=8bf1cb9e3c22ed27036d10466348c17338f7e8fd96541e6a3d3806436afb7f93
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-19-30-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-104.jsonl.gz" --pair 19 30 --mask 1 >/tmp/disc104
python -u "$p" verify "$f" "$h" "$s-grouped-104.jsonl.gz" --pair 19 30 --mask 1 --output /tmp/left104.gz >/tmp/ver104
h=$(gzip -dc /tmp/left104.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left104.gz "$h" "$s-weighted-104.jsonl.gz" --pair 19 30 --mask 1 >/tmp/wgt104
python -u "$p" verify /tmp/left104.gz "$h" "$s-weighted-104.jsonl.gz" --pair 19 30 --mask 1 --output /tmp/last104.gz >/tmp/end104
if grep -q 'union, maximal 0 0 0 0' /tmp/end104; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-103.json.gz" ef762c3ff20333385fac1b42e8a40c1f5a9c87222ceb63d28595981d05754c03 104 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --skip-empty --ledger "$s-grouped-104.jsonl.gz" --ledger "$s-weighted-104.jsonl.gz" >/tmp/all104
fi
python research/order3_case35_masked_certificate_cover.py "$f" 8bf1cb9e3c22ed27036d10466348c17338f7e8fd96541e6a3d3806436afb7f93 "$s-grouped-104.jsonl.gz" "$s-weighted-104.jsonl.gz" --case 19 30 1
gzip -dc research/results/case35-h19-19-31-mask1-postmask-frontier-104.json.gz | sha256sum
```
