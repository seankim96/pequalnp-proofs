# Case 35, unmasked OR(43,44) and kernel-checked ten-row receivers

L-meta-2625, checkpoint 79. Parent 0632fcb64ed82ed98e8781fd846d71339b6f95fb. The map at 2026-11-29T15:18:55.351Z marked the unit as a conjecture. The targeted desk issued no lease (not open). No lease was acquired, renewed or released. Reviewed the 107 fork refs and four authored PRs; #7762 and #8170 remain merged with checker acceptance and no actionable review.

## Ordered branch and direct SAT

Use the fixed physical prefix below, ending with raw OR(43,44). For the integer search, exactly 19 ANDs read guard 32, there are ten ordinary ANDs in total, and the suffix OR budget is 19. On the 52 positive and 468 negative boundary rows the sixth ordinary AND starts with 223 independent and 46 dependent products, 268 distinct and 108 maximal. Group discovery used four workers, width four and recursive bisection. The 12-second-per-objective weighted fallback had zero residual products. Thirty-nine integer certificates yield an OR floor of 20 and seventeen yield 21. Replay against the parent frontier:

```text
floor histogram [(20, 39), (21, 17)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
```

A second replay checks the two preloads from each certificate together. It enumerates each eligible certificate for every product by directly comparing signed row columns. Fifty-four certificates each have a product for which no other certificate in this ledger is eligible. Those same 54 cover every product, so the exact minimum for this generated ledger is 54. Both claims refer to the fixed branch and these available certificates.

```text
products, certificates, exact minimum in this ledger 268 56 54
redundant one-based certificate lines [43, 52]
```

Pinned CaDiCaL was run twice with 90 seconds per run on the freer physical prefix with at least 19 guard reads. All positive rows, operator bounds and shared-guard budget were enabled. The second run added three negative seeds from the ten-row witness (39,317,434 in zero-based negative-family numbering). Neither run decided the physical branch. The unrestricted 63-gate question remains open.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(43,44) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(43,44) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
```

## Ten-row receiver calculation inside Lean

Checkpoint 78 used an independently checked incidence translation and an integer covering theorem for the ten-row minimum. This new theorem formalizes the other direction: from the ten explicit input bit masks and the nineteen actual gates of the 45-wire case-35 prefix, evaluate every available sorted OR layout. Either operand can additionally be ANDed with guard wire 32. A donor must be true on all positive rows where the selected target is true and false on all negative rows where it is false. The theorem computes the exact list of qualifying donors for each of five targets. Only its original layout qualifies in each case.

The first seven bits of a column correspond to positive rows and the final three to negative rows. Operand code 2i is raw wire i, and 2i+1 is masked wire i. Filtering individual operands on forbidden negative rows is exact for OR. The final positive-row check is on their union. The proof uses Lean kernel reduction. It refers directly to the raw input masks and gate list. The match between those literals and the upstream boundary-row indices is checked separately below. This formal result certifies a ten-input test suite for five receiver observations, independent of the physical gate lower bound.

```text
ACCEPTED (check): PEqualNP.Research.PlaneReceiverTenRowDonors; axioms [propext]; kernel re-checked 1716 constants
```

Pinned Lean 4.36.0, checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906. Source and import guards and all manifest hashes checked. [One-file commit](https://github.com/seankim96/pequalnp-proofs/commit/8d0617d119b4fa809ba04bbff02be8d5ace49c41) · [Comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-ten-row-donors).

## Successor and reproducibility

```text
case35-h19-43-44-mask0-grouped-79.jsonl.gz [(20, 39), (21, 17)]
case35-h19-43-44-mask0-weighted-79.jsonl.gz []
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
fresh (42, 43, 0) 2649 332204 0 0 0
fresh (43, 44, 0) 2650 332232 0 0 0
ranks / sha256 9681 999c33014bb16b0e41c51de9b1a5318d508705b5d9d1bc80dfb71f7bd3a51124
covered / residual / maximal 1490 1095 899
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 241 280
mask / distinct / distinct missing / layouts missing 3 531 33 52
double-masked maximal representatives 25
next / down-set (0, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2704 340472 19 118 15 120 67 34f52885f32255555deeed1a61fe0f6b079aa5f1521d030e39f998933cfa3cc4
survivors with marginal but no common-pool coverage 0
```

From the research checkout with the pinned toolchain's cadical in CADICAL:

```sh
python research/order3_case35_43_44_certificate_cover.py
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 43 44 --all-positives --negative-seed 1 --negative-seed 2 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 43 44 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
cd /path/to/research-checkout
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-43-44-mask0-postmask-frontier-78.json.gz
h=86b66adc82d2322b538c96ada8d934828a1be777d0ecea3e00f7772a17c01d5c
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-43-44-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-79.jsonl.gz" --pair 43 44 --mask 0 >/tmp/disc79
python -u "$p" verify "$f" "$h" "$s-grouped-79.jsonl.gz" --pair 43 44 --mask 0 --output /tmp/left79.gz >/tmp/ver79
h=$(gzip -dc /tmp/left79.gz|sha256sum|cut -d' ' -f1)
python -u "$p" weighted /tmp/left79.gz "$h" "$s-weighted-79.jsonl.gz" --pair 43 44 --mask 0 >/tmp/wgt79
python -u "$p" verify /tmp/left79.gz "$h" "$s-weighted-79.jsonl.gz" --pair 43 44 --mask 0 --output /tmp/last79.gz >/tmp/end79
if grep -q 'union, maximal 0 0 0 0' /tmp/end79; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-78.json.gz" 3bbbcb762df87fad890619b5d93ab7122fdef1cd84d105483980e672aa3edbb0 79 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --ledger "$s-grouped-79.jsonl.gz" --ledger "$s-weighted-79.jsonl.gz" >/tmp/all79
fi
```

Check the input mapping from the research checkout:

```sh
PYTHONPATH=research python - <<'PYTHON'
import ast
from pathlib import Path
from order3_case35_ten_row_witnesses import ROWS, WIRES
from order3_prefix_search import test_rows
from order3_case35_star_packings import PREFIX13, POINT7
from order3_case35_receiver_menu import observations
s=Path("research/statements/PlaneReceiverTenRowDonors.txt").read_text()
rows=ast.literal_eval(s.split("let rows : List Nat := ",1)[1].splitlines()[0])
gates=ast.literal_eval(s.split("let gates : List (Bool × Nat × Nat) := ",1)[1].splitlines()[0].replace("true","True").replace("false","False"))
assert rows==[test_rows()[r][0] for r in ROWS]
assert [test_rows()[r][1] for r in ROWS]==[True]*7+[False]*3
assert tuple(gates)==PREFIX13+POINT7+((True,3,15),(False,12,42))
table=observations()
for k in WIRES:
    witness=table[0,k,2][1]
    donors=[p for p,v in table.items() if all(not ((witness if r<52 else ~witness) & (~v[1] if r<52 else v[1]) & (1<<r)) for r in ROWS)]
    assert donors==[(0,k,2)]
print("10 row masks and 19 gates agree with the original 520-row model; five singleton receiver lists checked.")
PYTHON
```

To replay the kernel judgement, copy the module and expected statement into the pinned upstream checkout and run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverTenRowDonors.lean research/statements/PlaneReceiverTenRowDonors.txt check`.
