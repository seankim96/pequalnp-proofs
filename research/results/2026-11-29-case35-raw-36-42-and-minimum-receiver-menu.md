# Case 35: unguarded OR(36,42) and a minimum AND/OR representative menu

L-meta-2625 checkpoint 75. Parent `f4c0ba14dbcab16967bfc488e67aa4021062ff10`. On 2026-11-29 the public map at 11:25:07 UTC listed a conjecture. The targeted desk returned “not open”; no lease was acquired, renewed or released. The fork had 103 heads before this run. The authored PR search returned four items. PRs #7762 and #8170 were merged, with acceptance comments and no review requests to address.

## Sixth ordinary AND in the fixed ordering

Continue checkpoint 74 with exactly 19 AND reads of guard 32, ten ordinary ANDs in total and at most 19 suffix ORs. Case 35 fixes the prefix through OR(39,40), AND(7,41), AND(3,15), OR(12,42), followed here by the unmasked OR(36,42). The 520 labeled inputs are 52 positive and 468 negative. There are 196 independent and six dependent sixth-AND truth columns; their union contains 198 columns (59 maximal).

Starting frontier SHA-256 (decompressed): `c44f065b8f78776831263bc65075732af122cab8f5e6ddb46d508c3f730afa1f`. The grouped search used four workers and groups of four with recursive bisection. Nineteen integer certificates gave an OR floor of 20, fourteen gave 21. All 198 columns were excluded. The weighted fallback, capped at 12 seconds per objective, had no survivors to test. Fresh enumeration with the cumulative ranks:

```text
case35-h19-36-42-mask0-grouped-75.jsonl.gz [(20, 19), (21, 14)]
case35-h19-36-42-mask0-weighted-75.jsonl.gz []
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
ranks / sha256 9481 30c452fb303a9b855d49f83235a72e5fb9b0b679f1e1f4aa15b88c8600eed97e
covered / residual / maximal 1474 1111 903
mask / distinct / distinct missing / layouts missing 0 969 840 843
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 241 280
mask / distinct / distinct missing / layouts missing 3 531 33 52
double-masked maximal representatives 25
next / down-set (36, 43, 0) 4
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2647 331849 0 107 0 107 30 cc65edce2a25a9b3a38568ee842159522973451107120817cc1fcf0ec4e3e73a
survivors with marginal but no common-pool coverage 0
```

The direct 63-gate SAT run allowed other suffix orderings. It fixed the same physical prefix, imposed operator and shared-guard bounds with at least 19 guard reads, and used all positives and negative seeds 1 and 2. Pinned CaDiCaL, 90-second wall budget:

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(36,42) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
```

The unrestricted 63-gate question remains open.

## Exact representative count when one AND or one OR observes the pair

Use the 45 physical prefix wires and a separately optional guard on each operand. The search may choose a different representative for each candidate and each gate operation. After the gate, its output is observed by a rowwise monotone unary continuation. There is no separate observation of the two chosen operands in this model. Signed dominance requires preserving correct positive and negative rows. This result also compares representative menus for all such continuations, which may be more general than physically realizable continuations.

AND has 81 maximal truth columns and OR has 964. Build a bipartite graph whose vertices are these tagged columns, with an edge if a *single* layout realizes both endpoints. A matching of size 47 supplies a representative for both endpoints of each matched edge. Cover unmatched vertices individually. This gives 81 + 964 − 47 = 998 representatives.

The saved certificate contains both these layouts and 998 tagged obligations. The independent verifier enumerates all 4,140 layouts. For each operation it checks that the selected layouts dominate every available output. For every available layout it counts how many packed obligations it can supply, checking that this number is at most one. Every adequate menu must supply each packed obligation: a rowwise monotone continuation can require preservation of exactly the success bits of its witness. Thus the lower and upper bounds coincide. The verification mode uses neither matching nor a maximal-column assumption. The 998 count is a menu cardinality and supplies no further circuit-size exclusions.

```text
maximal AND / OR columns, matched pairs 81 964 47
checked layouts, AND / OR signatures, menu upper bound, packing lower bound 4140 849 2585 998 998
checked layouts, AND / OR signatures, menu upper bound, packing lower bound 4140 849 2585 998 998
```

Certificate decompressed SHA-256: `feda90d1df854b846618f0a97e4c11348638bdd115572645df9bb36f4c81b5aa`.

The general packing implication is checked in Lean. The finite observations and both 998-entry witnesses are checked by the separate integer/bitset verifier. Pinned Lean 4.36.0 at upstream `d6055b1aa375c18ef3b75f121e506df4411fcfe9`. Plain-source and import guards passed, and each checker manifest digest matched its source.

```text
ACCEPTED (check): PEqualNP.Research.PlaneReceiverMenuPacking; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 1716 constants
```

[One-file commit](https://github.com/seankim96/pequalnp-proofs/commit/518dafc192ae33936f99bc06c179bbee622c9263) · [Compare against upstream](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-receiver-menu-packing).

## Replay

```sh
r=research/results
out=$(mktemp -d)
OPENBLAS_NUM_THREADS=1 python research/order3_case35_receiver_menu.py verify "$r/case35-receiver-menu-75.json.gz"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-74.json.gz" 457847dcd236ff31bca9359073fca32cf6edfaab993045302ee19416e55de9fe 75 "$out" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --ledger "$r/case35-h19-36-42-mask0-grouped-75.jsonl.gz" --ledger "$r/case35-h19-36-42-mask0-weighted-75.jsonl.gz"
```

Copy the Lean module and its expected statement into the pinned upstream checkout. Run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverMenuPacking.lean research/statements/PlaneReceiverMenuPacking.txt check`.
