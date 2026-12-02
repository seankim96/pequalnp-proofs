# Checkpoint 158 · Case 35 · raw OR(22,42)

Parent 3fa8b05ff9a7d900f861a19bc9d6ab4d1cd69e5d. The [project map](https://data.pequalnp.com/data/map/overview.d8789c8bf3cb.json) generated 2026-12-02T23:26:46.302Z lists L-meta-2625 as conjectural. Its desk row has three live reductions, zero open PRs and step status set_aside. No lease acquired. The seankim96 account has no open upstream PRs. #7762 and #8170 are merged with accepted checks and no actionable comments. Checked 204 fork heads.

## Case and conclusion

Use the seventeen-gate physical prefix of case 35, nineteen guard reads and the 63-gate budget. This gives ten ordinary ANDs and nineteen ORs in the suffix. Number ordinary operations starting after the physical prefix and omit guard reads. Fix operations 1–3 to AND(3,15), OR(12,42), raw OR(22,42). If operations 4 and 5 are both ORs, every continuation fails the budget. A tight pivot after operation 3 already needs at least seventeen further ORs, so a separating continuation must reach operation 6. Below are separate finite checks for both choices of operation 6. They do not cover prefixes with an ordinary AND at position 4 or 5.

### Operation 6 is AND

The input frontier (SHA-256 of decompressed bytes abf645f1877c8c332fd6293be9628a2ce7c417366d2cf7bb15ce45430e6b44ce) has 356 independent and 10 dependent truth products, 358 distinct and 171 maximal. Four workers ran grouped and weighted discovery and certificate replay within 900 seconds. The 108 grouped certificates leave seven products, four maximal. The four weighted certificates cover all seven. Each HiGHS call has a twelve-second cap. The three status-2 calls refer to infeasibility of auxiliary MILPs, not circuit infeasibility. The accepted bounds rely on integer certificate replay on all 52 positive flags and 468 negative rows. The independent audit traced 5,040 routes and found floors of 20 ORs for 269 products and 21 for 89. Only nineteen are available.

### Operation 6 is OR

After the fixed third operation the suffix can use at most seventeen further ORs. With k of those spent, at every negative input the pivot-false current wires must admit a cover of all positive flags of size at most 18−k. This follows by applying the fork's previously verified PlaneInitialCoverOrBudget to a single separating output. Include unrestricted copies masked by the guard in the initial pool. A masked new wire false at the pivot is dominated there by either the original wire or the guard.

For each pivot compute the exact minimum cover via a memoized recurrence. Select an uncovered flag, try every maximal available wire containing it and remove that wire's support. With k new ORs, the same test can reuse the original recurrence by enumerating subsets of those new wires that are false at the pivot. Older feasible covers remain available after enlarging the pool. Enumerate both inputs to each OR from all current wires and guard masks with replacement; this includes dependent layouts and repetitions. Count distinct ordered truth-column sequences.

* Of 2,652 fourth columns, 132 pass the fixed packing tests. Exact cover leaves 78. Each of the 54 additional exclusions separately has an 18-flag packing on the actual enlarged bank and a CaDiCaL UNSAT result for the 17-wire cover CNF (10 seconds per query). These UNSAT results concern wire covers. The archive stores all 54 witness sets.
* The 78 prefixes give 217,363 ordered fourth/fifth pairs. Only 34 pairs on 22 fourth columns meet the 16-wire cover bound on all pivots.
* Those pairs give 99,796 ordered fourth/fifth/sixth triples. None meets the 15-wire cover bound on all pivots. A second enumeration rebuilds the enlarged-bank set-cover recurrence per prefix and compares the survivor sets for every fifth and sixth extension. Total wall cap for the final exact-cover audit: 600 seconds.

## A lower bound for several outputs

PlaneOutputCoverOrBudget allows arbitrary initial color labels provided each pivot-false starting wire is monochromatic on the selected flags. If a finite family of pivot-false output supports jointly covers the flags, the number of initial colors is at most the number of selected output wires plus the number of charged ORs. In particular, starting with eighteen colors, two covering output wires still require sixteen charged ORs. The charge discounts an OR when its parents already contain flags joined by a path of earlier supports. The proof tracks color loss gate by gate, then maps every surviving color to a label represented by an output. One-file commit 9d779f71d1b683308a5d1283d1a5913d254731c4, based on upstream 684b26fdaa17073d3f831482c3a37458c942b1dc. [Compare the checked theorem](https://github.com/open-goat/pequalnp-proofs/compare/684b26fdaa17073d3f831482c3a37458c942b1dc...seankim96:research/l-meta-2625-output-cover-or-budget). Matched the pin, checker and definition-source hashes. The enumerations above were replayed by Python; the Lean checker verdict below is for the general theorem.

## Independent physical search

A separate CaDiCaL encoding fixed the twenty-gate physical prefix through OR(22,42), allowed 43 further gates with at most seventeen ORs, and required OR novelty on tight negative rows 46 and 198. Remaining guard reads were unrestricted. The 120-second run on 52 positive and seven negative rows timed out with no decoded candidate: UNKNOWN. The unrestricted 63-gate question remains open.

## Checks and next frontier

```text
ACCEPTED (check): PEqualNP.Research.PlaneOutputCoverOrBudget; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2178 constants
manifest {'rests_on': 1, 'defs': 94}
floor histogram [(20, 77), (21, 31)]
independent, dependent, union, maximal 5 2 7 4 de5882934cab36e084b622e2c33f51afea00e3ac4433360b579bd786b0c10074
0x8a08024080000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0)] floor 20
0xb8347ec00000000000000000000000001a3f60000000001fe003f6dd00000000000000000000000000000000000000000000000000000000000000a0a024080000 MILP statuses [(129, -8, 0)] floor 20
0x6c3fba00000000000000000000000000000000000037fa00ef7fdaa80000000000000000000000000000000000000000000000000000000000000a0c024080000 MILP statuses [(129, -8, 0)] floor 20
0x2e0000003bfc0000000000000073fc0000000000000000000003fc1fff8000000000000000000000000000c208024080000 MILP statuses [(129, -8, 0)] floor 20
floor histogram [(20, 4)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
banks / source routes 112 5040
(hops, final guard bit) / routes [((0, False), 4424), ((1, False), 383), ((1, True), 224), ((2, False), 9)]
best supplied floors (0 = unresolved) [(20, 269), (21, 89)]
minimum initial cover sizes [(13, 18), (14, 85), (15, 137), (16, 152), (17, 70), (18, 6)]
fourth OR columns / packing survivors / exact-cover survivors 2652 132 78
extra exclusions / first failing rows [(46, 42), (198, 12)]
post-fourth packing widths / SAT verdicts at cover limit 17 [(18, 54)] [('UNSAT', 54)]
fourth/fifth truth-column pairs / cover survivors / fourths with a surviving fifth 217363 34 22
fourth/fifth/sixth OR triples / cover survivors 99796 0
full-bank replays matched for fourth prefixes / fifth prefixes 78 34
first excluded truth column / pivot 0x10003 46
OR operands / seconds / verdict / encoded rows / decoded candidates 22 42 120 UNKNOWN 59 0
fresh (21, 42, 0) 2652 332737 0 0 0
fresh (22, 42, 0) 2652 332737 0 0 0
pivot column / products / layouts / row / further OR floor (16, 44, 0) 1 1 198 18
ranks / sha256 13275 8c8b5a96ee1e0f7487d04c925dfc745970fa684df559180135f6fcf1d09aa319
covered / residual / maximal 2475 110 108
mask / distinct / distinct missing / layouts missing 0 969 110 110
mask / distinct / distinct missing / layouts missing 1 897 0 0
mask / distinct / distinct missing / layouts missing 2 669 0 0
mask / distinct / distinct missing / layouts missing 3 531 0 0
double-masked maximal representatives 0
next / down-set (24, 42, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2648 331817 12 190 9 191 101 03ebc0c6a42cedbf88b996d349ce2ef8a3180cfb8d0a427fbd6c549017658e7f
survivors with marginal but no common-pool coverage 0
```

Run from the fork root with the repository's pinned Lean 4.36.0 toolchain, CaDiCaL and Python dependencies:

```bash
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneOutputCoverOrBudget.lean research/statements/PlaneOutputCoverOrBudget.txt check
OPENBLAS_NUM_THREADS=1 timeout 600 python research/order3_case35_tight_initial_cover.py 22 42 cadical --fifth --archive /tmp/cover-replay.json.gz
OPENBLAS_NUM_THREADS=1 python research/order3_case35_tight_pivot_search.py 22 42 --seconds 120 --novel --solver cadical --witness /tmp/witness158.txt
timeout 900 bash -s <<'LEDGERS'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-22-42-mask0-postmask-frontier-157.json.gz
h=abf645f1877c8c332fd6293be9628a2ce7c417366d2cf7bb15ce45430e6b44ce
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-22-42-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-158.jsonl.gz" --pair 22 42 --mask 0 >/tmp/disc158
python -u "$p" verify "$f" "$h" "$s-grouped-158.jsonl.gz" --pair 22 42 --mask 0 --output /tmp/left158.gz >/tmp/ver158
h=$(gzip -dc /tmp/left158.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left158.gz "$h" "$s-weighted-158.jsonl.gz" --pair 22 42 --mask 0 >/tmp/wgt158
python -u "$p" verify /tmp/left158.gz "$h" "$s-weighted-158.jsonl.gz" --pair 22 42 --mask 0 --output /tmp/last158.gz >/tmp/end158
LEDGERS
set -eu

export OPENBLAS_NUM_THREADS=1
r=research/results
s=$r/case35-h19-22-42-mask0
python research/order3_case35_pruning_audit.py "$s-postmask-frontier-157.json.gz" abf645f1877c8c332fd6293be9628a2ce7c417366d2cf7bb15ce45430e6b44ce "$s-grouped-158.jsonl.gz" "$s-weighted-158.jsonl.gz" >/tmp/all158
set -eu
r=research/results
s=$r/case35-h19-22-42-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-157.json.gz" "8d6cf97571421d5e3156dda8822a5fe972ab6ca3a7865cae0b889fb438a3e7fa" 158 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --case 16 43 1 --case 16 44 1 --case 18 42 0 --case 19 42 0 --case 21 42 0 --case 22 42 0 --prefix-packings lean/PEqualNP/Research/PlaneCase35ThirdOrPacking.lean --pivot "$r/case35-h19-16-44-mask0-pivot-153.json" --skip-empty --ledger "$s-grouped-158.jsonl.gz" --ledger "$s-weighted-158.jsonl.gz" >/tmp/pivotall158
```
