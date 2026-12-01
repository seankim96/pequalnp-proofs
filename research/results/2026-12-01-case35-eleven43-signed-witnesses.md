# L-meta-2625 — checkpoint 126, OR(11,43) with neither input masked

Parent research commit 886d05c61c7503a0e512f0160190d76acf15968d. The project map of 2026-12-01 14:27:42 UTC lists node 2625 as a conjecture. Reviewed 171 fork heads, the account's open upstream PRs (none), and the reviews of #7762 and #8170 (both merged, each with only an ACCEPTED intake message). No desk lease was taken or modified. This is an independent research subcase. The join instructions reserve upstream PRs for proofs of desk units.

## Scope and verdicts

In the inherited case-35 normal form, fix the third OR at (11,43,0), exactly 19 ANDs reading wire 32, ten ordinary ANDs and at most 19 suffix ORs. The previous frontier for the sixth ordinary AND includes 183 independent and 28 dependent products, 211 distinct, with 82 maximal representatives. Batches of up to four maximal products were tried and unsuccessful batches bisected. All independent products and half the dependent products were covered by 45 integer certificates. The 14 surviving dependent products had three maximal representatives. Weighted search on each representative yielded a further floor-20 certificate. Integer replay on the 52 positive and 468 negative rows leaves zero products. Discovery and replay together ran with a 600-second wall limit and four workers. Each MILP call inside weighted discovery had a 12-second limit. A MILP status or an unproductive objective alone establishes no circuit bound.

The separate CaDiCaL attempt retains the physical prefix and relaxes guard reads to at least 19. It returned UNKNOWN within its 180-second budget, with 59 rows encoded and no candidate decoded. The unrestricted 63-gate question remains open.

The three remaining representatives share positive flags 9 and 11. Their other two flags range over the three pairs of 35, 43 and 46. In the final 48-record ledger each representative has exactly one supplying record and the three are distinct. Every pair has the same least joint envelope. We tried the weighted search once on that envelope (180 seconds total, 12 seconds per MILP call). It produced no verified joint certificate; existence of a joint certificate remains UNKNOWN.

## What Lean checked

The Lean table contains actual positive and negative truth bits, in base-2^52 blocks. For each listed product, a single recorded pair of preload columns supplies both the first AND and that product (the member of the pair and the optional mask may be chosen separately for each target). A supplying column contains all required positive bits and no extra negative bits. The kernel verifies these containments and that every row is labelled with a floor of at least 20. The certificate arithmetic that justifies the labels, and completeness of the input frontier relative to the normal form, are checked by the integer replay and census. A separate bit-by-bit audit decoded the Lean source and matched its products, with no duplicates, to the authenticated parent frontier. This theorem establishes the signed witness matching; it does not formalize the whole circuit lower bound.

Pinned Lean 4.36.0 and official checker at base 28164b458838a782a295f813b2160036f737cbe7. Compared checker script, dependency manifest, toolchain pin and definition paths with observed upstream 2d9664e812df96a47b1a887373ac3dc93e3368e3. Local verdict ACCEPTED (check), using the archived statement. One-file fork commit a9d54e1c7724b225cb7d1aea97d6876a29e1c355. No upstream verdict for this auxiliary statement.

```text
group size, passed: [((2, True), 1), ((4, False), 15), ((4, True), 5)]
group size, passed: [((2, False), 12), ((2, True), 18)]
group size, passed: [((1, False), 3), ((1, True), 21)]
floor histogram [(20, 20), (21, 25)]
independent, dependent, union, maximal 0 14 14 3 d11b26122c028c3de9cb8b1b66dc1e7ba7cbc3fcf81bb7a70b82a8e824cb3abc
0x480000000a00 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0x400800000a00 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0x80800000a00 MILP statuses [(129, -8, 0), (129, 0, 0), (129, 4, 0), (97, -14, 0)] floor 20
floor histogram [(20, 3)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
independent / dependent / distinct 183 28 211
source records / selected records / product floors 48 48 [(20, 144), (21, 67)]
residual / maximal 14 ['0x80800000a00', '0x400800000a00', '0x480000000a00']
pair envelopes ['0x480800000a00']
singleton donors on maximal products [[48], [47], [46]]
0x480800000a00 [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor None
211 distinct source products independently matched; per-floor counts [(20, 144), (21, 67)]
PlaneCase35Eleven43SignedWitnesses 95 verified source hashes
case35-h19-11-43-mask0-grouped-126.jsonl.gz [(20, 20), (21, 25)]
case35-h19-11-43-mask0-weighted-126.jsonl.gz [(20, 3)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (11, 43, 0) 2652 332713 0 0 0
ranks / sha256 11408 55a025225041631efd92fe883ae3cc5028848fe3f60a5b462fcd57346a15b076
covered / residual / maximal 1619 966 850
mask / distinct / distinct missing / layouts missing 0 969 788 791
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (13, 36, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2648 331891 59 208 26 224 113 410c52d6e3cf3ecf8cb7cee505fecbfb069fb9ae6d27f28ac6d0baa5b1f84ed3
survivors with marginal but no common-pool coverage 0
```

## Reproduction from the research checkout

Use the repository's pinned environment. The complete census command checks all historical cases. The incremental session reused the authenticated parent archive after reproducing its 1617 covered, 968 residual and 851 maximal counts and the next triple.

```bash
timeout 600 bash <<'SEARCH'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-11-43-mask0-postmask-frontier-125.json.gz
h=116279d37d1e008fd80ae55b27a9ba78e57b76659de15788d4e62af7aea5f3ab
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-11-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-126.jsonl.gz" --pair 11 43 --mask 0 >/tmp/disc126
python -u "$p" verify "$f" "$h" "$s-grouped-126.jsonl.gz" --pair 11 43 --mask 0 --output /tmp/left126.gz >/tmp/ver126
h=$(gzip -dc /tmp/left126.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left126.gz "$h" "$s-weighted-126.jsonl.gz" --pair 11 43 --mask 0 >/tmp/wgt126
python -u "$p" verify /tmp/left126.gz "$h" "$s-weighted-126.jsonl.gz" --pair 11 43 --mask 0 --output /tmp/last126.gz >/tmp/end126
SEARCH
python research/order3_case35_signed_witness_table.py
PYTHONPATH=research timeout 180 python -c 'from order3_case35_h19_weighted_floor import discover_weighted; result, statuses = discover_weighted(0x480800000a00); print(statuses, result and result[-1])'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Eleven43SignedWitnesses.lean research/statements/PlaneCase35Eleven43SignedWitnesses.txt check
set -eu
r=research/results
s=$r/case35-h19-11-43-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-125.json.gz" "11eb119357d2952ba3853bec494a88d4549837b6c52aaca7f589398fd86d1695" 126 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --skip-empty --ledger "$s-grouped-126.jsonl.gz" --ledger "$s-weighted-126.jsonl.gz" >/tmp/all126
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 11 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit126.txt --solver "$CADICAL"
```

SHA-256 of decompressed archives

```text
bf0e50db4b88e12c01820084aac014cbb6bafff4b048be17f0b52660aa47caa1  case35-h19-11-43-mask0-grouped-126.jsonl.gz
35c4377bb5bdaa5c8a904e51a2e35014e94619ae3d0630728a96710ba4629d00  case35-h19-11-43-mask0-weighted-126.jsonl.gz
410c52d6e3cf3ecf8cb7cee505fecbfb069fb9ae6d27f28ac6d0baa5b1f84ed3  case35-h19-13-36-mask0-postmask-frontier-126.json.gz
55a025225041631efd92fe883ae3cc5028848fe3f60a5b462fcd57346a15b076  case35-h19-postmask-ranks-126.json.gz
```
