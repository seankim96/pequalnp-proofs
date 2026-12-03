# Checkpoint 159 · Case 35 · raw OR(24,42)

Parent cdf0636b5dbc762a0c29a731c2dc9715bb2fac76. [Project map](https://data.pequalnp.com/data/map/overview.8820a953457b.json) at 2026-12-03T00:26:10.972Z: L-meta-2625 is conjectural. Desk step set_aside, three live reductions, zero open PRs. No lease acquired. Reviewed 205 fork heads and the account's open upstream PRs (none). #7762 and #8170 are both merged with accepted checks and no outstanding review changes.

## Fixed case

Fix the seventeen physical gates of case 35, nineteen guard reads, ten ordinary ANDs and nineteen ORs in the suffix of the 63-gate budget. Number suffix operations with guard reads omitted. Fix operations 1–3 to AND(3,15), OR(12,42), raw OR(24,42). Rows are the 52 positive flags followed by 468 negative inputs. A tight negative pivot after operation 3 needs seventeen further ORs. If operations 4 and 5 are ORs, no continuation fits the budget; here are both possible choices at 6.

* **AND at 6.** The authenticated product frontier has 190 independent and nine dependent products, 191 distinct and 101 maximal. Uncompressed SHA-256: 03ebc0c6a42cedbf88b996d349ce2ef8a3180cfb8d0a427fbd6c549017658e7f. Within a 900-second cap, four workers found 56 grouped certificates leaving ten products (two maximal). Two weighted certificates then close all ten. The two HiGHS calls had a twelve-second cap apiece and both returned status zero. A separate audit rechecked the integer certificates on all 520 inputs, traced 2,610 source routes, and recovered an OR floor of 20 for 113 products and 21 for 78. Both exceed nineteen.
* **OR at 6.** An exact cover at a negative input uses current wires that are false there and jointly accept all 52 positive inputs. With k further ORs spent after operation 3, every pivot needs a cover by at most 18−k wires (PlaneInitialCoverOrBudget). Enumerate all OR operands with replacement, including all current wires and guard masks. The fixed packing filter retains 88 of 2,648 fourth columns. Exact cover leaves 55. All 33 additional rejections have individually replayed 18-flag packings and independent 17-wire cover CNFs returning UNSAT (ten seconds per query). Of 153,068 ordered fourth/fifth column pairs, sixteen pass at all pivots. None of 46,912 sixth extensions passes. Rebuilding the enlarged wire banks and resolving the cover recurrence per prefix reproduces all fifth/sixth survivor sets. This census had a 600-second cap.

## Kernel-checked concrete fourth columns

PlaneCase35Fourth24Packing certifies all 33 additional fourth columns from the exact-cover test. The statement encodes the 46 initial truth columns, grants all 46 guard-masked copies, and adds the selected fourth column. Three explicit sets of eighteen positive flags suffice, using negative rows 46 and 198 (indices 98 and 250 in the joined table). For each listed fourth column, the kernel verifies that each initial wire false at the designated pivot covers at most one designated flag. For every subsequent AND/OR gate list, a separating output therefore needs at least seventeen further ORs false on that pivot. Only sixteen ORs remain at this position. The theorem is about these explicit banks; the extraction of the banks from the physical prefix and the broader case counts were checked separately. Verified the source and dependency hashes against upstream 65f896b0118200fdc0efc00e4a1eb06cd9293ea7. One-file commit b2dcdfde22b0cef4ad09ff1543bf56a2999494eb. [Comparison](https://github.com/open-goat/pequalnp-proofs/compare/65f896b0118200fdc0efc00e4a1eb06cd9293ea7...seankim96:research/l-meta-2625-fourth24-packing).

## Intervening AND

Fix operation 4 to raw OR(5,13). This was the raw fourth column with the most surviving consecutive-OR partners (three; ties broken by truth-column integer). Let operation 5 be an AND of any earlier operands, allowing either operand to be guard-masked. Each such AND is a raw intersection or the same intersection masked by the guard. For each distinct fifth column, enumerate operation 6 as OR and test the 16-wire cover cap; for each surviving sixth column enumerate operation 7 as OR and test the 15-wire cap. The enlarged-bank recurrence tests all rows at which the earlier fourth bank still needed more than fifteen wires. All other rows already have a small enough cover before these three gates. The 900-second finite census examined 902 distinct AND columns. It left 0 triples after the seventh operation. The archive records the surviving triples as hexadecimal truth columns; passing this necessary cover test supplies no circuit witness.

## Separate SAT search

CaDiCaL had 120 seconds for a 63-gate circuit with physical prefix fixed through raw OR(24,42), 43 gates left, at most seventeen ORs, unrestricted remaining guard reads, and OR novelty on negative rows 46 and 198. The initial encoding used 52 positive inputs and seven negatives. No candidate decoded, timeout UNKNOWN. This run supplies no unrestricted lower bound or circuit.

## Replay results and next frontier

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35Fourth24Packing; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2187 constants
manifest {'rests_on': 1, 'defs': 94}
floor histogram [(20, 31), (21, 25)]
independent, dependent, union, maximal 10 0 10 2 def47ca59e717e1efd68f69b5f84751da040c65f06bea7685839151bc6f29948
0x9a00024080000 MILP statuses [(129, -8, 0)] floor 20
0x8b00024080000 MILP statuses [(129, -8, 0)] floor 20
floor histogram [(20, 2)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
banks / source routes 58 2610
(hops, final guard bit) / routes [((0, False), 2283), ((1, False), 205), ((1, True), 116), ((2, False), 6)]
best supplied floors (0 = unresolved) [(20, 113), (21, 78)]
minimum initial cover sizes [(13, 18), (14, 74), (15, 123), (16, 163), (17, 83), (18, 7)]
fourth OR columns / packing survivors / exact-cover survivors 2648 88 55
extra exclusions / first failing rows [(46, 23), (198, 10)]
post-fourth packing widths / SAT verdicts at cover limit 17 [(18, 33)] [('UNSAT', 33)]
fourth/fifth truth-column pairs / cover survivors / fourths with a surviving fifth 153068 16 14
fourth/fifth/sixth OR triples / cover survivors 46912 0
full-bank replays matched for fourth prefixes / fifth prefixes 55 16
first excluded truth column / pivot 0x10003 46
fourth truth column / raw operands 0xdddd8160fd8680822ac77e1ba382907c4fc1f010127dc5e331ec092680856ec9f6428b8901ec000091001352dda9c05926b65b9022d52aafc8adb000100024040f (5, 13)
fifth AND distinct truth columns 902
extension counts {'sixth_columns_tested': 2598428, 'sixth_columns_surviving': 2706, 'seventh_extensions_tested': 8194033, 'seventh_extensions_surviving': 0}
surviving fifth AND columns 0
OR operands / seconds / verdict / encoded rows / decoded candidates 24 42 120 UNKNOWN 59 0
fresh (22, 42, 0) 2652 332737 0 0 0
fresh (24, 42, 0) 2648 331817 0 0 0
pivot column / products / layouts / row / further OR floor (16, 44, 0) 1 1 198 18
ranks / sha256 13333 56100abe022bac87f192b397daf3d9b252ef28da257f3dfdc8e727e35f7f68dc
covered / residual / maximal 2477 108 107
mask / distinct / distinct missing / layouts missing 0 969 108 108
mask / distinct / distinct missing / layouts missing 1 897 0 0
mask / distinct / distinct missing / layouts missing 2 669 0 0
mask / distinct / distinct missing / layouts missing 3 531 0 0
double-masked maximal representatives 0
next / down-set (25, 42, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2651 332498 36 262 35 262 127 c414360441462fe5bb476ccc5e895257bd9a2f2193e556a5e81c1d7f216cd921
survivors with marginal but no common-pool coverage 0
```

Run from the fork root with pinned Lean 4.36.0, Python research dependencies and CaDiCaL on PATH:

```bash
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fourth24Packing.lean research/statements/PlaneCase35Fourth24Packing.txt check
OPENBLAS_NUM_THREADS=1 timeout 600 python research/order3_case35_tight_initial_cover.py 24 42 cadical --fifth --archive /tmp/fourth-cover159.json.gz
OPENBLAS_NUM_THREADS=1 timeout 900 python research/order3_case35_intervening_and.py 24 42 0xdddd8160fd8680822ac77e1ba382907c4fc1f010127dc5e331ec092680856ec9f6428b8901ec000091001352dda9c05926b65b9022d52aafc8adb000100024040f --archive /tmp/intervening159.json.gz
OPENBLAS_NUM_THREADS=1 python research/order3_case35_tight_pivot_search.py 24 42 --seconds 120 --novel --solver cadical --witness /tmp/witness159.txt
timeout 900 bash -s <<'LEDGERS'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-24-42-mask0-postmask-frontier-158.json.gz
h=03ebc0c6a42cedbf88b996d349ce2ef8a3180cfb8d0a427fbd6c549017658e7f
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-24-42-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-159.jsonl.gz" --pair 24 42 --mask 0 >/tmp/disc159
python -u "$p" verify "$f" "$h" "$s-grouped-159.jsonl.gz" --pair 24 42 --mask 0 --output /tmp/left159.gz >/tmp/ver159
h=$(gzip -dc /tmp/left159.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left159.gz "$h" "$s-weighted-159.jsonl.gz" --pair 24 42 --mask 0 >/tmp/wgt159
python -u "$p" verify /tmp/left159.gz "$h" "$s-weighted-159.jsonl.gz" --pair 24 42 --mask 0 --output /tmp/last159.gz >/tmp/end159
LEDGERS
set -eu

export OPENBLAS_NUM_THREADS=1
r=research/results
s=$r/case35-h19-24-42-mask0
python research/order3_case35_pruning_audit.py "$s-postmask-frontier-158.json.gz" 03ebc0c6a42cedbf88b996d349ce2ef8a3180cfb8d0a427fbd6c549017658e7f "$s-grouped-159.jsonl.gz" "$s-weighted-159.jsonl.gz" >/tmp/all159
set -eu
r=research/results
s=$r/case35-h19-24-42-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-158.json.gz" "8c8b5a96ee1e0f7487d04c925dfc745970fa684df559180135f6fcf1d09aa319" 159 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --case 16 43 1 --case 16 44 1 --case 18 42 0 --case 19 42 0 --case 21 42 0 --case 22 42 0 --case 24 42 0 --prefix-packings lean/PEqualNP/Research/PlaneCase35ThirdOrPacking.lean --pivot "$r/case35-h19-16-44-mask0-pivot-153.json" --skip-empty --ledger "$s-grouped-159.jsonl.gz" --ledger "$s-weighted-159.jsonl.gz" >/tmp/pivotall159
```
