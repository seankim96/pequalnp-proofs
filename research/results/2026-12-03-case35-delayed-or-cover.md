# Checkpoint 160 · Case 35 · arbitrary AND gates between ORs

Parent 7c415de063164dd9533a6b1e22db6977fbf84912. The [project map](https://data.pequalnp.com/data/map/overview.07bffe07b751.json) at 2026-12-03T01:30:37.549Z lists L-meta-2625 as conjectural. The desk has set it aside with three live reductions. No lease acquired or changed. Checked 206 fork heads, zero open upstream PRs by seankim96, and merged PRs #7762 and #8170.

## Case and verdict

Keep the 17 physical prefix gates of case 35 and nineteen guard reads. Two of the nineteen guard-reading ANDs are in the prefix. The 46-gate suffix in this split has seventeen such ANDs, ten ordinary ANDs and nineteen ORs. In ordinary gate numbering, fix AND(3,15), OR(12,42), and raw OR(25,42). On the 52 positive and 468 negative tests, even granting unlimited ANDs and arbitrary reuse after this prefix, there is no continuation with the remaining seventeen ORs. This conclusion is a finite enumeration using the pivot-cover necessary condition. The unrestricted 63-gate problem remains open.

**Verified Lean result.** For the 46 explicit wires after OR(25,42) and their 46 guard-masked copies, take any additional wire. Ten concrete packings each select eighteen positive flags and one negative pivot. If the additional wire is true at that pivot, or covers at most one of its flags, every continuation separating those eighteen flags from the pivot needs at least seventeen further pivot-false ORs. Spending one OR to create the wire leaves only sixteen. The proof quantifies over all AND/OR continuations and output indices. Evaluating the ten conditions on the 2,651 direct candidate wires gives exactly the 78 survivors from exact cover. The core checker verifies the theorem on the literal bank. The extraction, enumeration and counts below were run separately. [Isolated one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/95954280805a7c715b82aac8921242bacff39536...seankim96:research/l-meta-2625-fourth25-cover).

**Why arbitrary ANDs are covered.** Take the wire bank immediately after the last OR and grant every nonempty conjunction of its wires. These are exactly the wires obtainable before the next OR if ANDs are free. At each negative pivot a false conjunction has a false factor containing its positive support. Adding conjunctions cannot reduce the minimum number of pivot-false wires needed to cover all flags. By PlaneInitialCoverOrBudget, after an OR with q ORs left this minimum cannot exceed q+1. On a pivot where the existing cover exceeds that cap, the new OR must be false there and participate in the cover. If one operand has no positive support, the other operand's false factor already dominates the new OR there. We may discard such pairs. For the other pairs we enumerate all unions and solve the cover on the uncovered flags with one fewer slot. Pivots already within budget stay within budget. The code aborts if no tight pivot exists, so dropping zero-positive terms cannot silently prune a feasible branch. A separating output needs at least eighteen subsequent ORs from the 45-wire bank, since its initial maximum cover is nineteen. It must therefore pass the fifth-OR screen.

For OR(25,42) the full intersection closure has 12,071 distinct wires, of which 159 hit a positive flag. One independent replay rebuilt it in reverse generator order at every surviving path and formed unions before testing pivots. The complete survivor sets after each OR agreed with those for the direct-OR search. The counts are 78, 34, 0. Raw OR(11,21) was also replayed through the fourth additional OR with counts 21, 74, 6, 0.

**Broader frontier.** Fix just AND(3,15), OR(12,42), then allow ANDs anywhere before and between all later ORs. There are eighteen ORs left. The four-level archive contains every surviving ordered prefix through four additional ORs. Its column table is sorted by truth-column integer. Each branch stores the first column index, three counts for levels two through four, and the three subsequent column indices for each surviving path. Counts are necessary-condition survivors; a path is not a circuit witness. The fifth-level expansion of all 21,408 paths returned zero. Thus no separator with at most eighteen more ORs exists on this bank, even with arbitrarily many binary AND gates between ORs. This discharges all 106 legacy sixth-AND residual third columns for this parent, including the formerly suggested OR(0,13). The 106 were the intermediate legacy count before the stronger screen. The archived four-level survivors are for replay and do not remain open.

**Lifting to the physical parent.** The 45-wire bank is the 43-wire physical bank plus AND(3,15) and OR(12,42). Arbitrarily many free ANDs already generate AND(3,15). If the first suffix OR outputs OR(12,42), allowing arbitrary ANDs before it gives only conjunctions of physical wires, all of which can instead be rebuilt from the granted bank. Thus the first ordinary AND need not be fixed. More generally any first OR that is dominated (larger positive support and smaller negative support on the substituting wire) by a conjunction from the granted bank can be replaced; subsequent AND/OR gates are monotone on each row. Spending that one OR leaves at most eighteen in the nineteen-OR split.

**Next research frontier.** Before the first suffix OR, the 43 physical wires generate 12,052 nonempty conjunction columns. Intersect all conjunctions with identical positive support: this gives 92 realizable canonical conjunctions, each dominating its group. All first-OR outputs are dominated by one of 3,954 pairwise unions of those 92 columns. Of those, 108 are already dominated by a conjunction from the closed grant. Removing further dominated unions leaves 2,905 maximal representatives for the nineteen-OR branch. These are a sufficient family to screen, not witnesses or a claim of minimality. The archive case35-first-or-envelopes-160.json.gz lists the representatives as sorted hexadecimal truth columns. Continue with a different first-OR grant, or cover several representatives at once; the old fixed OR(12,42) subtree is exhausted. As a next target, maximal representative 2617 (zero-based archive index) could discharge three representatives if its 18-OR continuation is excluded. This score checks which target positive flags the grant covers and which negative bits it removes from the intersection of all original generators covering those flags. It ties for the largest single-grant coverage. A 90-second-budget screen of the next OR alone found a cover-admissible pair for this grant. Across all 2,905 grants, 2,814 admitted such a pair and 91 had no tight pivot at this level. No further representatives were excluded by that screen. Other guard counts, OR budgets and physical prefixes remain open.

**Legacy case** with fourth and fifth ordinary gates both OR. For sixth AND, 82 integer certificates cover all 262 distinct product columns. Independent routing verified all 3,690 source routes and all 520 truth rows. For sixth OR, no extension meets the size-15 cover cap. 54 separate 17-cover CNFs returned UNSAT with ten seconds allowed each. The grouped discovery and verification had a 900-second budget, direct OR cover 600 seconds, original physical-prefix CaDiCaL 90 seconds. With 59 encoded rows and no decoded candidate the physical SAT result is UNKNOWN. No general lower bound follows from that run.

## Reproducibility

Pinned Lean 4.36.0, upstream 95954280805a7c715b82aac8921242bacff39536. Source and definition manifest hashes matched upstream definitions. The four-level search used four workers and a 300-second cap per implementation. Both cached/subset runs finished. An initial direct four-level cross-check timed out at 300 seconds after 106 complete branches. The incomplete suffix of that cross-check is UNKNOWN. The first augmented-bank replay had a 600-second cap and timed out after confirming at least the first 250 of 373 branches. Its unvisited branches were UNKNOWN in that invocation. Overlapping range replays used a 600-second cap per invocation and applied verified tight-pivot tests early. The overlapping run starting at index 150 reached its cap after confirming at least 200 branches. The tail run completed all 73 branches from index 300. The combined checks cover all 373 branches and reproduce the full five-level tree. Range counts below start from the indicated offset and are not additive across overlaps. The fifth-level run used four workers and a 240-second cap. The focused full-intersection replay had 600 seconds. Partial / timed-out work is never classified as UNSAT.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35Fourth25Cover; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2183 constants
manifest {'rests_on': 1, 'defs': 94}
witness rows (negative-input indices) [46, 48, 198, 200, 377, 379, 46, 46, 46, 198]
rejection signatures / total / rejected / survive 64 2651 2573 78
minimum simultaneous packings / number of minimum subfamilies / first basis 6 3 (1, 4, 6, 7, 8, 9)
private exclusions per witness [0, 0, 0, 0, 0, 0, 12, 12, 12, 12]
banks / source routes 82 3690
(hops, final guard bit) / routes [((0, False), 3237), ((1, False), 286), ((1, True), 164), ((2, False), 3)]
best supplied floors (0 = unresolved) [(20, 191), (21, 71)]
minimum initial cover sizes [(13, 18), (14, 85), (15, 137), (16, 152), (17, 70), (18, 6)]
fourth OR columns / packing survivors / exact-cover survivors 2651 132 78
extra exclusions / first failing rows [(46, 42), (198, 12)]
post-fourth packing widths / SAT verdicts at cover limit 17 [(18, 54)] [('UNSAT', 54)]
fourth/fifth truth-column pairs / cover survivors / fourths with a surviving fifth 217333 34 22
fourth/fifth/sixth OR triples / cover survivors 99794 0
full-bank replays matched for fourth prefixes / fifth prefixes 78 34
first excluded truth column / pivot 0x10003 46
OR operands / seconds / verdict / encoded rows / decoded candidates 25 42 90 UNKNOWN 59 0
full intersection closure replay / level / parents 1 1
full intersection closure replay / level / parents 2 78
full intersection closure replay / level / parents 3 34
case35-h19-delayed-or-frontier-160.json.gz 350088 5ef153cdecc6e94bfd550c4b2336342a12a381d2872b8b023bea7222bca53f24
rebuilt initial and two-OR search 373 22006
ordered surviving OR prefixes by length [373, 22006, 43340, 21408]
first ORs with / without a surviving four-OR continuation 68 305
independent direct replay of complete branches 106
four-OR survivors with a fifth OR searched / ordered fifth-OR survivors / first columns surviving 21408 0 0
physical-bank conjunctions / canonical terms / OR envelopes 12052 92 3954
covered by grant / residual / maximal 108 3846 2905
best next first-OR grant: zero-based index / representatives it would cover / truth column 2617 3 0xff76fedfffffff7dd5faabfd5d7d6fa3bb7f6fefedb7fadfef5bf6dd7f7abbf6abbf7576fe93ffff6effecad27debff6d949bd6fdd6ad55437524111241811121f
number of tied largest grants 2
Counter({'has a second OR': 2814, 'no tight pivot': 91})
next grant has a second OR
closures []
verified first columns / further prefix counts 50 [1193, 364, 0, 0]
verified first columns / further prefix counts 100 [3534, 3056, 1302, 0]
verified first columns / further prefix counts 150 [7021, 11296, 4800, 0]
verified first columns / further prefix counts 200 [9590, 18735, 9390, 0]
verified first columns / further prefix counts 250 [12560, 20687, 9402, 0]
checking ordered first columns [start,stop) 150 373
verified first columns / further prefix counts 50 [2569, 7439, 4590, 0]
verified first columns / further prefix counts 100 [5539, 9391, 4602, 0]
verified first columns / further prefix counts 150 [9429, 18790, 9354, 0]
verified first columns / further prefix counts 200 [13460, 24609, 11832, 0]
checking ordered first columns [start,stop) 300 373
verified first columns / further prefix counts 50 [4031, 5819, 2478, 0]
verified first columns / further prefix counts 73 [5556, 13254, 7254, 0]
fresh (24, 42, 0) 2648 331817 0 0 0
fresh (25, 42, 0) 2651 332498 0 0 0
pivot column / products / layouts / row / further OR floor (16, 44, 0) 1 1 198 18
ranks / sha256 13415 fc0b5d7ea7a87b28eec44cfb53e0725c7667b62990ee1118ee8f1877ecc77b90
covered / residual / maximal 2479 106 106
mask / distinct / distinct missing / layouts missing 0 969 106 106
mask / distinct / distinct missing / layouts missing 1 897 0 0
mask / distinct / distinct missing / layouts missing 2 669 0 0
mask / distinct / distinct missing / layouts missing 3 531 0 0
double-masked maximal representatives 0
next / down-set (0, 13, 0) 1
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2713 342400 9 215 8 215 112 e6389d8aec50fd94c743187d2601cc8c6b9bba6f60ebd2a83ef2c93b0d686010
survivors with marginal but no common-pool coverage 0
```

Run at fork root with Python research dependencies and CaDiCaL on PATH.

```bash
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fourth25Cover.lean research/statements/PlaneCase35Fourth25Cover.txt check
python research/order3_case35_tight_initial_cover.py 25 42 cadical --fifth --archive /tmp/direct25.json.gz
python research/order3_case35_delayed_or_cover.py 25 42 --depth 3
python research/order3_case35_delayed_or_cover.py 11 21 --depth 4
python research/order3_case35_delayed_or_frontier.py 0 373 /tmp/full-four.jsonl
python research/order3_case35_delayed_or_fifth.py research/results/case35-h19-delayed-or-frontier-160.json.gz /tmp/full-five.jsonl
python research/order3_case35_delayed_or_replay.py research/results/case35-h19-delayed-or-frontier-160.json.gz
python research/order3_case35_first_or_envelopes.py --archive /tmp/first-or-reps.json.gz
python research/order3_case35_tight_pivot_search.py 25 42 --seconds 90 --novel --solver cadical --witness /tmp/possible-witness.txt
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-25-42-mask0-postmask-frontier-159.json.gz
h=c414360441462fe5bb476ccc5e895257bd9a2f2193e556a5e81c1d7f216cd921
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-25-42-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-160.jsonl.gz" --pair 25 42 --mask 0 >/tmp/disc160
python -u "$p" verify "$f" "$h" "$s-grouped-160.jsonl.gz" --pair 25 42 --mask 0 --output /tmp/left160.gz >/tmp/ver160
h=$(gzip -dc /tmp/left160.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left160.gz "$h" "$s-weighted-160.jsonl.gz" --pair 25 42 --mask 0 >/tmp/wgt160
python -u "$p" verify /tmp/left160.gz "$h" "$s-weighted-160.jsonl.gz" --pair 25 42 --mask 0 --output /tmp/last160.gz >/tmp/end160
set -eu

export OPENBLAS_NUM_THREADS=1
r=research/results
s=$r/case35-h19-25-42-mask0
python research/order3_case35_pruning_audit.py "$s-postmask-frontier-159.json.gz" c414360441462fe5bb476ccc5e895257bd9a2f2193e556a5e81c1d7f216cd921 "$s-grouped-160.jsonl.gz" "$s-weighted-160.jsonl.gz" >/tmp/all160
set -eu
r=research/results
s=$r/case35-h19-25-42-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-159.json.gz" "56100abe022bac87f192b397daf3d9b252ef28da257f3dfdc8e727e35f7f68dc" 160 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --case 16 43 1 --case 16 44 1 --case 18 42 0 --case 19 42 0 --case 21 42 0 --case 22 42 0 --case 24 42 0 --case 25 42 0 --prefix-packings lean/PEqualNP/Research/PlaneCase35ThirdOrPacking.lean --pivot "$r/case35-h19-16-44-mask0-pivot-153.json" --skip-empty --ledger "$s-grouped-160.jsonl.gz" --ledger "$s-weighted-160.jsonl.gz" >/tmp/pivotall160
```
