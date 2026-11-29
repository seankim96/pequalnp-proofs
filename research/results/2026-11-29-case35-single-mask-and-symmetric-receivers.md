# Case 35: single-guard branches and unordered receiver pairs

L-meta-2625, checkpoint 74, parent `b6eceafb06ed48115796d497f1b5f2b3b1b25e15`. The public map generated at 2026-11-29T10:23:33.289Z listed a conjecture. The targeted desk returned no lease (not open). No lease to renew or release. The fork had 102 branches before this session. The account had four upstream PRs. #7762 and #8170 were merged with acceptance comments and no outstanding changes.

## Sixth ordinary AND

Fix the case-35 prefix through OR(39,40), AND(7,41), AND(3,15), OR(12,42). Use exactly 19 ANDs reading wire 32, ten ordinary ANDs total, at most 19 suffix ORs, and a third OR column (19 AND 32) OR j. Each branch started against the same 9,250-rank checkpoint-73 archive (decompressed SHA-256 `a15d3a4041c65b6c0b585d565a8f1a0e36d600dab9188c537171364fa9e64777`). Wire 43 equals AND(3,15), and wire 44 equals OR(12,42). The two later wires are available at the same cost as the other already-computed wires. Grouped discovery used four workers, width four and recursive bisection. The weighted fallback uses a 12-second cap per objective, one thread per MILP. Replay the retained witnesses with integer arithmetic. Only a checked floor above 19 discharges a candidate.

| Inputs | Independent | Dependent | Distinct | Floor 20 witnesses | Floor 21 witnesses | Surviving after branch replay |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 19, 42 | 231 | 6 | 234 | 23 | 14 | 0 |
| 19, 43 | 153 | 14 | 153 | 14 | 3 | 0 |
| 19, 44 | 509 | 184 | 664 | 91 | 53 | 0 |

The frontiers contain 1051 branch/product occurrences and 1048 distinct product columns across the three branches. The new ledgers contain 198 replayed floor witnesses. Fresh enumeration and the next frontier:

```text
case35-h19-19-42-mask1-grouped-74.jsonl.gz [(20, 23), (21, 14)]
case35-h19-19-42-mask1-weighted-74.jsonl.gz []
case35-h19-19-43-mask1-grouped-74.jsonl.gz [(20, 14), (21, 3)]
case35-h19-19-43-mask1-weighted-74.jsonl.gz []
case35-h19-19-44-mask1-grouped-74.jsonl.gz [(20, 91), (21, 53)]
case35-h19-19-44-mask1-weighted-74.jsonl.gz []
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
ranks / sha256 9448 457847dcd236ff31bca9359073fca32cf6edfaab993045302ee19416e55de9fe
covered / residual / maximal 1470 1115 904
mask / distinct / distinct missing / layouts missing 0 969 844 847
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 241 280
mask / distinct / distinct missing / layouts missing 3 531 33 52
double-masked maximal representatives 25
next / down-set (36, 42, 0) 4
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2648 331993 10 196 6 198 59 c44f065b8f78776831263bc65075732af122cab8f5e6ddb46d508c3f730afa1f
survivors with marginal but no common-pool coverage 0
```

Direct physical 63-gate query with the same baseline prefix followed by AND(19,32), OR(42,45). CaDiCaL from the pinned distribution, 90 seconds wall-clock, all positives, negative seeds 1 and 2, operator and shared-guard constraints, at least 19 guard reads. This admits more continuations than the sixth-ordinary-AND subcase. Actual verdict:

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(42,45) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
```

The unrestricted 63-gate question remains open.

## Two wires observed by symmetric monotone receivers

The new theorem characterizes when a donor family preserves the existence of a successful wire pair for every rowwise monotone receiver invariant under exchanging its two inputs. Compare both the intersection and union of the truth columns in the direction required by the row label. One donor pair must work simultaneously on all rows. In a two-bit row these comparisons are exactly comparison of the number of live inputs. In the reverse direction a receiver that tests these comparisons separates any candidate lacking a donor. This is a restricted receiver reduction; an arbitrary suffix may observe the two inputs asymmetrically.

Finite enumeration on the same prefix (operand mask bits 1 and 2 select guarding the left and right input respectively). A single global exchange of wire names differs from allowing the receiver to observe just the unordered pair on each row. For the latter, both AND and OR must coincide to produce the same signature. These counts add no exclusions to the sixth-AND ledger.

```text
guarded layouts 4140
global-swap distinct pairs / maximal 2850 1081
rowwise symmetric signatures / maximal 2848 1075
equal symmetric observations across different global pairs [(12, 42, 0), (30, 44, 1)]
equal symmetric observations across different global pairs [(17, 19, 3), (30, 39, 3)]
OR-only signatures 2585
```

Repository checker on upstream `455a877677c89c27c9863de716fb0bc41414cc09`, Lean 4.36.0, source and import guards passed, manifest hashes checked.

```text
ACCEPTED (check): PEqualNP.Research.PlaneUnorderedPreloadCover; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 1715 constants
```

[One-file commit](https://github.com/seankim96/pequalnp-proofs/commit/fea12fb64420bcd987fdde598abc9a9d4a656b0e) · [Compare against upstream](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-unordered-preload-cover).

## Replay

```sh
r=research/results
out=$(mktemp -d)
set --
for j in 42 43 44; do
  for kind in grouped weighted; do
    set -- "$@" --ledger "$r/case35-h19-19-$j-mask1-$kind-74.jsonl.gz"
  done
done
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-73.json.gz" a15d3a4041c65b6c0b585d565a8f1a0e36d600dab9188c537171364fa9e64777 74 "$out" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 "$@"
python research/order3_case35_unordered_preload_cover.py
```

Copy the Lean module and statement into the pinned upstream checkout. Run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneUnorderedPreloadCover.lean research/statements/PlaneUnorderedPreloadCover.txt check`.
