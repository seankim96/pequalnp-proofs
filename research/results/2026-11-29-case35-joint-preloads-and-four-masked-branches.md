# Case 35 · four doubly guarded third-OR branches and joint preload substitution

L-meta-2625, checkpoint 73. Parent research commit `0e7cc900eeeb0b8fd5785a0b68db9f1bf8adeb15`. The project map (09:19:03 UTC on 2026-11-29) still marked the unit as a conjecture. The targeted desk returned no assignment (not open). No lease was acquired, renewed, or released. The fork had 101 heads at the start. All four authored upstream PRs were merged. #7762 and #8170 had acceptance comments and no review changes to make.

## Integer certificate replay

The fixed case-35 prefix ends in OR(39,40), AND(7,41), AND(3,15), OR(12,42). It fixes exactly 19 AND reads of guard wire 32, ten ordinary ANDs in total, and a suffix allowance of at most 19 ORs. For each selected pair (i,j), the next normalized OR column is (i AND guard) OR (j AND guard). The table counts possible sixth ordinary AND truth columns for this local gate ordering. A column may occur in both the independent and dependent families. Counts are distinct within each branch; products in different branches may also coincide.

Started all four searches from the *same* checkpoint-72 archive of 9,072 ranks (decompressed SHA-256 `504714425b18944f4aced07bfbca522e05780c9f6879433b921862f57382c98d`). The first branch consumes the published 278-product frontier. The other three input frontiers are included for reproducibility. Grouped discovery uses four workers, group width four with recursive bisection, and deterministic packing. A weighted fallback has a 12-second MILP limit per objective and one thread per solver. A status code or a timeout is never an exclusion. Each retained certificate passes the integer replay at its claimed floor of 20 or 21. Fresh enumeration uses the verified cumulative ranks, including the earlier masked (19,36,1) branch and the full set of common independent pairs.

| Wires | Independent | Dependent | Union | Maximal | Grouped (floor, count) | Weighted (floor, count) | Survivors |
| --- | ---: | ---: | ---: | ---: | --- | --- | ---: |
| 14,19 | 273 | 94 | 278 | 107 | [(20, 27), (21, 20)] | [] | 0 |
| 16,19 | 334 | 113 | 339 | 120 | [(20, 28), (21, 16)] | [] | 0 |
| 18,19 | 254 | 91 | 259 | 105 | [(20, 25), (21, 13)] | [] | 0 |
| 19,23 | 302 | 105 | 307 | 113 | [(20, 29), (21, 20)] | [] | 0 |

All 1,183 branch/product occurrences were discharged (1,172 distinct bit patterns across the four input frontiers). The 178 grouped certificates replay with 109 floors of 20 and 69 floors of 21. No weighted MILP call was needed. Replaying just the first three batches already reduced the fourth branch from 307 products to 277; the fourth batch was discovered independently on the larger 307-product frontier.

## Remaining obligations

Enumerate all 45 available wires, including wires 43 and 44. Compare every two-operand/mask encoding to a direct bit-table evaluation, then check the residual maximal cover using the negative-bit-complement subset order. The per-mask counts can overlap because different encodings yield the same truth column. The marginal-only count at the end of the log measures what would be lost by allowing different certificates to supply different required columns. It contributes no exclusions.

```text
case35-h19-14-19-mask3-grouped-73.jsonl.gz [(20, 27), (21, 20)]
case35-h19-14-19-mask3-weighted-73.jsonl.gz []
case35-h19-16-19-mask3-grouped-73.jsonl.gz [(20, 28), (21, 16)]
case35-h19-16-19-mask3-weighted-73.jsonl.gz []
case35-h19-18-19-mask3-grouped-73.jsonl.gz [(20, 25), (21, 13)]
case35-h19-18-19-mask3-weighted-73.jsonl.gz []
case35-h19-19-23-mask3-grouped-73.jsonl.gz [(20, 29), (21, 20)]
case35-h19-19-23-mask3-weighted-73.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (19, 36, 1) 2646 331099 0 0 0
fresh (14, 19, 3) 2649 329697 0 0 0
fresh (16, 19, 3) 2649 329697 0 0 0
fresh (18, 19, 3) 2649 329697 0 0 0
fresh (19, 23, 3) 2649 329700 0 0 0
ranks / sha256 9250 a15d3a4041c65b6c0b585d565a8f1a0e36d600dab9188c537171364fa9e64777
covered / residual / maximal 1452 1133 907
mask / distinct / distinct missing / layouts missing 0 969 844 847
mask / distinct / distinct missing / layouts missing 1 897 241 261
mask / distinct / distinct missing / layouts missing 2 669 249 288
mask / distinct / distinct missing / layouts missing 3 531 33 52
double-masked maximal representatives 25
next / down-set (19, 42, 1) 6
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2647 331358 12 231 6 234 75 9157f533c82cc1a6a99397172ed9c8fe41f8741bb557f326ba68c90403befbcd
survivors with marginal but no common-pool coverage 0
```

## Physical size-63 SAT subcase

In the direct encoding append AND(14,32), AND(19,32), OR(45,46) after OR(12,42). This charges two explicit guard gates. Use the pinned CaDiCaL with a 90-second wall limit, the operator and shared-guard bounds, at least 19 guard reads, all 52 positive rows and negative seeds 1 and 2. The relaxation checked by the integer ledgers concerns a specific ordering of the sixth ordinary AND. The SAT query admits other suffix orderings. Actual output:

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(14,32) then AND(19,32) then OR(45,46) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
```

The unrestricted 63-gate lower bound remains open.

## Lean theorem

`PlaneJointPreloadCover` characterizes replacement of an arbitrary tuple of observed wires by one tuple from a donor family. On a positive row, every original true slot must stay true; on a negative row, every donor true slot must have been true before. One joint donor meeting all those constraints exists for each candidate iff transferring success works for every rowwise monotone continuation. Necessity uses a single separating continuation: on positive rows require all original true slots; on negative rows detect any newly true slot. Separately valid replacements for individual coordinates can be incompatible: on a positive row the donors (true,false) and (false,true) separately match the two coordinates of (true,true), yet both fail the continuation AND. The theorem characterizes this mathematical relaxation. It does not assert anything about the physical cost of producing a donor.

Pinned upstream `9ca06043237747809a3a6219655e096323c14063`, Lean 4.36.0. The project's source/import guard passed and each reported module digest matched.

```text
ACCEPTED (check): PEqualNP.Research.PlaneJointPreloadCover; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 1715 constants
```

[One-file commit](https://github.com/seankim96/pequalnp-proofs/commit/127e8d11eec888bb4119168c1b5c19f91e801725) · [Compare against upstream](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-joint-preload-cover).

## Replay

Run from the research branch root. The log reports the decompressed SHA-256 of each successor artifact. Output is deterministic after decompression.

```sh
r=research/results
out=$(mktemp -d)
set --
for pair in 14-19 16-19 18-19 19-23; do
  for kind in grouped weighted; do
    set -- "$@" --ledger "$r/case35-h19-$pair-mask3-$kind-73.jsonl.gz"
  done
done
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python research/order3_case35_extend_masked_frontier.py \
  "$r/case35-h19-postmask-ranks-72.json.gz" 504714425b18944f4aced07bfbca522e05780c9f6879433b921862f57382c98d 73 "$out" \
  --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 "$@"
```

For the kernel replay, copy the new Lean module and its statement into the pinned upstream checkout. Run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneJointPreloadCover.lean research/statements/PlaneJointPreloadCover.txt check`.
