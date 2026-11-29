# Case 35: OR(36,43) and the minimum cost of preparing representative layouts

L-meta-2625, checkpoint 76. Research parent `a51ee836bad0141ef693735e3afd0856e0cce917`. The public map at 12:21:34 UTC, 2026-11-29, still marked this unit as a conjecture. The targeted desk returned “not open”. No lease was acquired, renewed or released. The fork had 104 heads. Four authored upstream PRs were found; #7762 and #8170 are merged with checker acceptance and no outstanding requested changes.

## Sixth ordinary AND

Continue the fixed case-35 prefix through OR(39,40), AND(7,41), AND(3,15), OR(12,42); fix the next OR column to unmasked OR(36,43). Exactly 19 ANDs read guard 32, ten ordinary ANDs total, at most 19 suffix ORs. The 52 positive and 468 negative tests give 107 independent and zero dependent candidate products, with 30 maximal representatives. The parent frontier has decompressed SHA-256 `cc65edce2a25a9b3a38568ee842159522973451107120817cc1fcf0ec4e3e73a`.

Grouped integer discovery used four workers, width four, and recursive bisection. Nine replayed certificates gave OR floor 20, five gave OR floor 21. No product survived; the weighted fallback (12 seconds per objective) was unnecessary. Re-enumeration from the cumulative ranks and successor:

```text
case35-h19-36-43-mask0-grouped-76.jsonl.gz [(20, 9), (21, 5)]
case35-h19-36-43-mask0-weighted-76.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (19, 36, 1) 2646 331099 0 0 0
fresh (14, 19, 3) 2649 329697 0 0 0
fresh (16, 19, 3) 2649 329697 0 0 0
fresh (18, 19, 3) 2649 329697 0 0 0
fresh (19, 23, 3) 2649 329700 0 0 0
fresh (19, 42, 1) 2647 331358 0 0 0
fresh (19, 43, 1) 2646 331154 0 0 0
fresh (19, 44, 1) 2710 341629 0 0 0
fresh (36, 42, 0) 2648 331993 0 0 0
fresh (36, 43, 0) 2647 331849 0 0 0
ranks / sha256 9495 222d8b98102ebe44db4f6e35dc627b35691b1625044c70ab529386f3787de18a
covered / residual / maximal 1478 1107 902
mask / distinct / distinct missing / layouts missing 0 969 836 839
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 241 280
mask / distinct / distinct missing / layouts missing 3 531 33 52
double-masked maximal representatives 25
next / down-set (36, 44, 0) 4
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2648 331902 223 350 94 414 248 7d4020d7ca417cfe9ad5a063c14c5db6d69dba284851087e5027e745181361f0
survivors with marginal but no common-pool coverage 0
```

Pinned CaDiCaL explored the 63-gate physical prefix including OR(36,43), with operator bounds, shared-guard budget, at least 19 guard reads, all positives, negative seeds 1 and 2, and a 90-second wall budget. The remaining gate ordering is freer than the integer branch's. Actual outcome:

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(36,43) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
```

The unrestricted 63-gate question remains open.

## Simultaneous optimum for representative count and guard preparation

Use the 4,140 pair/mask layouts from checkpoint 75. The receiver is one AND or one OR followed by a rowwise monotone unary continuation; the replacement may depend on the chosen operation. Define the setup cost of a layout to be the number of distinct required masked operand columns missing from the 45 prefix-wire truth columns on the 520 rows. Thus reusing a present column costs zero and a newly required mask costs one. Identical masks needed twice by one layout cost only once. Different menu entries are prepared independently: there is no cross-entry sharing. This accounts for preparing a collection of test layouts, not the cost of one circuit or the number of ANDs in its suffix.

One explicit menu simultaneously minimizes the number of layouts (998) and the total extra guard cost (209). It has 799 entries costing zero, 189 costing one, and ten costing two. A larger menu also cannot get below 209 in this model. The sum objective attains 1,207. To certify each objective, assign nonnegative integer weights to tagged receiver observations. For every available layout, the total weight it can cover is at most its cost in that objective. A sufficient menu must cover every tagged observation and must therefore pay at least the total weight. The selected menu is checked for coverage on all 849 AND and 2,585 OR signatures. Each dual is checked against all 4,140 layouts. The two separate minima imply optimality of this same menu for every nonnegative linear combination of the two costs.

HiGHS dual simplex discovery used at most 60 seconds per objective, for three objectives. The verification pass ignores the floating-point solution and uses Python integers and 520-bit comparisons. Both passes printed:

```text
entry price / guard price / layouts / guard ANDs / primal / dual / cost histogram 1 1 998 209 1207 1207 [(0, 799), (1, 189), (2, 10)]
entry price / guard price / layouts / guard ANDs / primal / dual / cost histogram 1 0 998 209 998 998 [(0, 799), (1, 189), (2, 10)]
entry price / guard price / layouts / guard ANDs / primal / dual / cost histogram 0 1 998 209 209 209 [(0, 799), (1, 189), (2, 10)]
entry price / guard price / layouts / guard ANDs / primal / dual / cost histogram 1 1 998 209 1207 1207 [(0, 799), (1, 189), (2, 10)]
entry price / guard price / layouts / guard ANDs / primal / dual / cost histogram 1 0 998 209 998 998 [(0, 799), (1, 189), (2, 10)]
entry price / guard price / layouts / guard ANDs / primal / dual / cost histogram 0 1 998 209 209 209 [(0, 799), (1, 189), (2, 10)]
```

Saved certificate SHA-256 (decompressed): `f8cd5cca288ed41268f41f970b427f4ecf157fb936162ed06488743fb094314c`.

The general weighted packing inequality is the new Lean theorem. It uses a separating monotone continuation to show that an adequate menu supplies each obligation, and then sums the charges by obligation and by layout. The finite instance and its numerical costs are checked separately. Upstream `b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906`, pinned Lean 4.36.0; source/import guards and manifest hashes checked.

```text
ACCEPTED (check): PEqualNP.Research.PlaneReceiverMenuWeightedPacking; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1716 constants
```

[One-file commit](https://github.com/seankim96/pequalnp-proofs/commit/ea13019eb31a3eca1a8c9f4a3d910536a7089ccb) · [Compare against upstream](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-weighted-receiver-menu).

## Replay

```sh
r=research/results
out=$(mktemp -d)
OPENBLAS_NUM_THREADS=1 python research/order3_case35_weighted_receiver_menu.py verify "$r/case35-weighted-receiver-menu-76.json.gz"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-75.json.gz" 30c452fb303a9b855d49f83235a72e5fb9b0b679f1e1f4aa15b88c8600eed97e 76 "$out" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --ledger "$r/case35-h19-36-43-mask0-grouped-76.jsonl.gz" --ledger "$r/case35-h19-36-43-mask0-weighted-76.jsonl.gz"
```

Copy the Lean module and expected statement into the pinned upstream checkout, then run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverMenuWeightedPacking.lean research/statements/PlaneReceiverMenuWeightedPacking.txt check`.
