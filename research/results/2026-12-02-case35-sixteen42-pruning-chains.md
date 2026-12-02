# Checkpoint 149 · L-meta-2625 · OR(16,42) and guarded source pruning

Parent 16ab377c7886e6f6771666ad9a629c517de5ac67. The [project map](https://data.pequalnp.com/data/map/overview.79ef7f9a8bee.json) at 2026-12-02T14:19:17.822Z marks the parent conjectural. The desk set the unit aside and lists three live reductions. This session held no lease. Inspected 194 fork heads, zero open author PRs, and merged PRs #7762 and #8170, both accepted with no outstanding review changes.

## Product census

Fix case 35, exactly 19 guard-reading AND gates, ten ordinary AND gates, at most 19 suffix ORs. After AND(3,15) and OR(12,42), the third OR column is wire 16 OR wire 42 without masks. Enumerate the sixth ordinary AND products with two additional variable ORs in independent and dependent configurations. The authenticated parent frontier has 463 independent and 47 dependent products with 42 in common, giving 468 distinct products and 216 maximal ones.

A four-worker grouped search with group size four and recursive bisection produced 129 certificates. Integer replay removed 450 products. Five weighted certificates for the remaining maximal products removed all 18 residual products. The actual cap was 900 seconds combined for discovery, replay and fallback, with 12 seconds per single-threaded weighted MILP call. The five weighted witnesses passed integer replay. The best available floors assign at least 20 ORs to 341 products and at least 21 to 127. Both exceed 19. The augmented cumulative census independently enumerates the same column with no remaining products.

## Guarded source-pruning lemma

When a source is deleted, the replacement wire may itself be deleted later. The Lean theorem composes any finite chain of signed-dominating replacements with one common guard. Every original wire has a single final wire and a single mask choice that work on every row, both for an unmasked original read and for an already masked read. The proof combines mask choices with Boolean OR and inducts over the chain. The conclusion concerns semantic availability of a read; any physical cost of realizing a mask still belongs to the circuit budget.

The accompanying audit replays source deletion for the 134 certificate banks, matches each resulting bank to the implementation, traces all 6,030 original sources to their final donors, and tests both incoming mask choices. Twelve sources used two successive replacements. The Lean theorem is general; the bank audit and the combinatorial cost replays were run separately in Python.

Pinned Lean 4.36.0 and the repository checker at 8107bd7567fb95beace18a8200901e8054d78065. ACCEPTED (check): PEqualNP.Research.PlaneGuardedPruningChains; axioms [propext]; kernel re-checked 2154 constants. Verified 95 manifest hashes and compared the definition sources with upstream 78821ecd2e9b261da9475a5371403f3e2f944b61. Single-file fork commit 56f7566cd5f784e166a40e86bb9eb121122e954e.

A separate physical-prefix CaDiCaL search used 180 seconds, at least 19 guard reads, operator bounds, all positive tests and seeded negatives. It ended UNKNOWN with 59 encoded rows and zero decoded candidates. Unrestricted 63-gate existence is still unresolved.

## Reproduce from the research branch

```bash
timeout 900 bash -s <<'REPLAY'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-16-42-mask0-postmask-frontier-148.json.gz
h=65a6c3d814982162a4b59032f5dd2cb6a2842bd85cfeb2acdaaa667df7c3a72a
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-16-42-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-149.jsonl.gz" --pair 16 42 --mask 0 >/tmp/disc149
python -u "$p" verify "$f" "$h" "$s-grouped-149.jsonl.gz" --pair 16 42 --mask 0 --output /tmp/left149.gz >/tmp/ver149
h=$(gzip -dc /tmp/left149.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left149.gz "$h" "$s-weighted-149.jsonl.gz" --pair 16 42 --mask 0 >/tmp/wgt149
python -u "$p" verify /tmp/left149.gz "$h" "$s-weighted-149.jsonl.gz" --pair 16 42 --mask 0 --output /tmp/last149.gz >/tmp/end149

REPLAY
OPENBLAS_NUM_THREADS=1 python research/order3_case35_pruning_audit.py research/results/case35-h19-16-42-mask0-postmask-frontier-148.json.gz 65a6c3d814982162a4b59032f5dd2cb6a2842bd85cfeb2acdaaa667df7c3a72a research/results/case35-h19-16-42-mask0-{grouped,weighted}-149.jsonl.gz
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGuardedPruningChains.lean research/statements/PlaneGuardedPruningChains.txt check
set -eu
r=research/results
s=$r/case35-h19-16-42-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-148.json.gz" "85a45150147d1d76e49fcd8389dae20bea5c33dbcfd523d5ad50238eb4c023eb" 149 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --skip-empty --ledger "$s-grouped-149.jsonl.gz" --ledger "$s-weighted-149.jsonl.gz" >/tmp/all149


CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 16 42 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit149.txt --solver "$CADICAL"
```

## Replay and next frontier

```text
group size, passed: [((4, False), 44), ((4, True), 10)]
group size, passed: [((2, False), 36), ((2, True), 52)]
group size, passed: [((1, False), 5), ((1, True), 67)]
floor histogram [(20, 89), (21, 40)]
independent, dependent, union, maximal 14 4 18 5 15ea0f8c517770475e0a786ec106207a93a959644370514dfe108a58a68301d4
0x8a00024088000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0xa08024088000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0x200034081000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0x36000fed8000000000000000000003f7c0000001e7b9efb00000000000200034089000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0x7f42d640000000000000000000000003a1762785e882ea4004090040000036000fed8000000000000000000003f7c0000001e7b9efb00000000000a00034089000 MILP statuses [(129, -8, 0)] floor 20
floor histogram [(20, 5)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
independent / dependent / overlap / union 463 47 42 468
best supplied floors (0 = unresolved) [(20, 341), (21, 127)]
banks / source routes 134 6030
(hops, final guard bit) / routes [((0, False), 5295), ((1, False), 455), ((1, True), 268), ((2, False), 12)]
best supplied floors (0 = unresolved) [(20, 341), (21, 127)]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(16,42) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
fresh (16, 36, 1) 2649 331883 0 0 0
fresh (16, 42, 0) 2652 332741 0 0 0
ranks / sha256 12710 ca65b5992e59354d3a79efd496a18a2b6bf60c4fade9e54fe6953a141918aa7c
covered / residual / maximal 1663 922 828
mask / distinct / distinct missing / layouts missing 0 969 754 757
mask / distinct / distinct missing / layouts missing 1 897 194 210
mask / distinct / distinct missing / layouts missing 2 669 157 194
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (16, 42, 1) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2651 332339 2 81 2 81 51 6c6ee86e423c962669f4232bdcc57c6c87ea1684746143c703711dd2bc3de912
survivors with marginal but no common-pool coverage 0
```
