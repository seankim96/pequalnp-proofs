# Case 35, unmasked OR(36,44) and shared guard masks

L-meta-2625, checkpoint 77. Fork parent 8c191b5310791fa31d6525e7614429b9beae9fde. The public map generated 2026-11-29T13:24:04.374Z lists a conjecture. The targeted desk returned no lease (not open). No lease acquired, renewed or released. Checked the fork's 105 heads and the author's upstream PRs. Both #7762 and #8170 are merged with checker acceptance and no actionable review.

## Fixed prefix

Use the physical prefix in the SAT log below, and the order-normalized branch of checkpoint 76 with exactly 19 ANDs reading guard 32, ten ordinary ANDs in total and at most 19 suffix ORs. Test all 52 positive and 468 negative boundary rows. For the sixth ordinary AND, there are 350 independent and 94 dependent columns, 414 in their union, 248 maximal. The parent frontier SHA-256 after decompression is 7d4020d7ca417cfe9ad5a063c14c5db6d69dba284851087e5027e745181361f0.

Four workers tried groups of four with recursive bisection and integer replay. Weighted MILP fallback uses a 12-second limit per objective. Only integer certificates meeting the floor were counted. The grouped and fallback replay logs follow.

```text
floor histogram [(20, 72), (21, 40)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
```

A separate 63-gate physical circuit run allowed more suffix orders, at least 19 reads, operator and shared-guard bounds, all positive seeds and negative seed indices 1 and 2. Pinned CaDiCaL, 90-second wall budget.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(36,44) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
```

The unrestricted question remains open. Continuation data:

```text
case35-h19-36-44-mask0-grouped-77.jsonl.gz [(20, 72), (21, 40)]
case35-h19-36-44-mask0-weighted-77.jsonl.gz []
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
fresh (36, 44, 0) 2648 331902 0 0 0
ranks / sha256 9607 fad8f3071509a254ce3e787a9b110831b87e4c883627c8e7f068866aa74aa602
covered / residual / maximal 1482 1103 901
mask / distinct / distinct missing / layouts missing 0 969 832 835
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 241 280
mask / distinct / distinct missing / layouts missing 3 531 33 52
double-masked maximal representatives 25
next / down-set (42, 43, 0) 4
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2649 332204 0 120 0 120 42 8f8e0fd7eb61308914e35d46ad9410727819fae5b3573836aac933cc849262b4
survivors with marginal but no common-pool coverage 0
```

## Exact optimum with masks shared across menu entries

Allow a common bank of masked operands for all entries of the 45-wire receiver menu from checkpoint 76. Observations use one AND or OR and rowwise monotone unary continuation; menu choice may depend on the operation. An absent operand column counts once across the entire menu. Existing columns cost zero. The same 998-entry menu that minimizes independent preparation cost (209) uses just five distinct missing columns in total: mask wire 14, 16, 18, 19 or 23 with wire 32. Among the 30 possible missing columns this is the unique minimum bank.

For each k in that list, consider OR(wire 0, AND(wire k, wire 32)). Test all 4,140 layouts for dominance on the positive rows and reverse dominance on the negative rows. Only the original layout can supply that observation, so every sufficient menu needs that mask. All five are distinct and absent at the prefix. Conversely, the independently replayed menu covers all 849 AND and 2,585 OR signatures and uses precisely those masks. Larger menus cannot reduce the bank below five. This counts shared resources for representing alternatives. It does not imply that a single physical circuit must compute these five masks.

```text
entry price / guard price / layouts / guard ANDs / primal / dual / cost histogram 1 1 998 209 1207 1207 [(0, 799), (1, 189), (2, 10)]
entry price / guard price / layouts / guard ANDs / primal / dual / cost histogram 1 0 998 209 998 998 [(0, 799), (1, 189), (2, 10)]
entry price / guard price / layouts / guard ANDs / primal / dual / cost histogram 0 1 998 209 209 209 [(0, 799), (1, 189), (2, 10)]
forced layout and shared mask (0, 14, 2) 14
forced layout and shared mask (0, 16, 2) 16
forced layout and shared mask (0, 18, 2) 18
forced layout and shared mask (0, 19, 2) 19
forced layout and shared mask (0, 23, 2) 23
available mask columns, necessary and sufficient masks, feasible layouts, menu size 30 5 1665 998
```

The Lean lemma proves inclusion of every forced resource in a sufficient bank and the resulting cardinality bound. The concrete uniqueness witnesses, table coverage and menu costs were checked by integer replay. Pinned Lean 4.36.0 at upstream b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906, source/import guard and checker manifest checked.

```text
ACCEPTED (check): PEqualNP.Research.PlaneReceiverMenuSharedMasks; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1716 constants
```

[Checked one-file commit](https://github.com/seankim96/pequalnp-proofs/commit/f99846090b560b0436aff4fe23d2a6f5ba8e7912) · [Compare](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-shared-receiver-masks).

## Replay

Run `python research/order3_case35_shared_receiver_masks.py` to check the concrete resource claim. Copy the module and statement to the pinned project and run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverMenuSharedMasks.lean research/statements/PlaneReceiverMenuSharedMasks.txt check`. To repeat the finite branch search:

```sh
set -eu
cd /path/to/research-checkout
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-36-44-mask0-postmask-frontier-76.json.gz
h=7d4020d7ca417cfe9ad5a063c14c5db6d69dba284851087e5027e745181361f0
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-36-44-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-77.jsonl.gz" --pair 36 44 --mask 0 >/tmp/disc77
python -u "$p" verify "$f" "$h" "$s-grouped-77.jsonl.gz" --pair 36 44 --mask 0 --output /tmp/left77.gz >/tmp/ver77
h=$(gzip -dc /tmp/left77.gz|sha256sum|cut -d' ' -f1)
python -u "$p" weighted /tmp/left77.gz "$h" "$s-weighted-77.jsonl.gz" --pair 36 44 --mask 0 >/tmp/wgt77
python -u "$p" verify /tmp/left77.gz "$h" "$s-weighted-77.jsonl.gz" --pair 36 44 --mask 0 --output /tmp/last77.gz >/tmp/end77
if grep -q 'union, maximal 0 0 0 0' /tmp/end77; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-76.json.gz" 222d8b98102ebe44db4f6e35dc627b35691b1625044c70ab529386f3787de18a 77 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --ledger "$s-grouped-77.jsonl.gz" --ledger "$s-weighted-77.jsonl.gz" >/tmp/all77
fi
```
