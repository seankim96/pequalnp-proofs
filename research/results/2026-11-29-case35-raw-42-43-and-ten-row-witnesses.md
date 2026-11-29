# Case 35, unmasked OR(42,43) and ten-row witnesses

L-meta-2625, checkpoint 78. Parent 6b9486fe1d0c27a533565f1a1a0ac782a30b6fa3. The map generated 2026-11-29T14:28:34.765Z listed a conjecture. The targeted desk did not issue a lease (not open). No lease held, renewed or released. Checked the 106 fork heads and four authored PRs. #7762 and #8170 were accepted and merged; neither has actionable review feedback.

## Fixed third OR, sixth ordinary AND

Continue checkpoint 77 through the unmasked OR(42,43), with the ordered prefix recorded verbatim in the SAT output below. The integer branch fixes exactly 19 ANDs reading guard wire 32, ten ordinary ANDs in total and at most 19 suffix ORs. On all 52 positive and 468 negative boundary rows there were 120 independent, zero dependent and 42 maximal sixth-AND products. Four workers searched groups of at most four with recursive bisection. Integer certificate replay used all 520 rows. Weighted MILP fallback has a 12 second budget per objective and had zero residual products. Sixteen OR floors of 20 and two floors of 21 cover every product. For the freer physical prefix, CaDiCaL had a 90-second wall budget, operator bounds, at least 19 guard reads and the seeds listed in the replay command. The unrestricted 63-gate problem remains open.

```text
floor histogram [(20, 16), (21, 2)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(42,43) with at least 19 ANDs reading wire 32: UNKNOWN, 56 encoded rows, 0 decoded candidates
```

Re-enumeration and continuation hashes:

```text
case35-h19-42-43-mask0-grouped-78.jsonl.gz [(20, 16), (21, 2)]
case35-h19-42-43-mask0-weighted-78.jsonl.gz []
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
ranks / sha256 9625 3bbbcb762df87fad890619b5d93ab7122fdef1cd84d105483980e672aa3edbb0
covered / residual / maximal 1486 1099 900
mask / distinct / distinct missing / layouts missing 0 969 828 831
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 241 280
mask / distinct / distinct missing / layouts missing 3 531 33 52
double-masked maximal representatives 25
next / down-set (43, 44, 0) 4
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332232 136 223 46 268 108 86b66adc82d2322b538c96ada8d934828a1be777d0ecea3e00f7772a17c01d5c
survivors with marginal but no common-pool coverage 0
```

## Exact minimum test size for the five forced masked layouts

For each k in {14,16,18,19,23}, the obligation is OR(wire 0, AND(wire k,wire 32)) on the 45-wire prefix. Require that only its original sorted operand pair and mask can dominate this OR observation (superset on positive inputs, subset on negative inputs). A test suite succeeds precisely if it contains a row ruling out every alternative for each k. These five fixed obligations are the scope of the minimum.

Among the 520 rows, rows 5,14,16,22,25,41,48,91,369,486 (zero-based indices, positive rows first) jointly distinguish all five. The replay compares all 20,695 alternatives. The 9,960 different sets of separating rows reduce to 19 constraints: each is the conflict set of an actual competitor, and every full conflict set contains at least one of them. Each of the 520 rows hits a subset of the 19 constraints. Replacing a row by a row that hits a superset can only help, leaving 19 maximal row types. The replay constructs the exact 19 integer covering inequalities from the circuit truth columns and checks byte equality with the Lean statement. Independent exhaustive dynamic programming also returns ten. This finite computation uses no external solver or timeout.

Pinned Lean 4.36.0 checks that every nonnegative integer cover of those inequalities uses at least ten rows. Source and import guard, verifier manifest hashes and the kernel verdict were checked in upstream checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906. The circuit-to-incidence translation and concrete ten-row upper witness are independently checked in Python. This result concerns the size of a test suite only.

```text
donor comparisons, distinct conflict sets, core constraints 20695 9960 19
row patterns, maximal patterns, exact optimum 47 19 10
zero-based boundary rows [5, 14, 16, 22, 25, 41, 48, 91, 369, 486]
ACCEPTED (check): PEqualNP.Research.PlaneReceiverTenRowLowerBound; axioms [propext, Quot.sound]; kernel re-checked 1718 constants
```

[Single-file Lean commit](https://github.com/seankim96/pequalnp-proofs/commit/467cd5f3d621698428c761c2edfd52cc76be6f3b) · [Compare](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-ten-row-witnesses).

## Replay

```sh
python research/order3_case35_ten_row_witnesses.py
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 42 43 --all-positives --negative-seed 1 --negative-seed 2 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
cd /path/to/research-checkout
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-42-43-mask0-postmask-frontier-77.json.gz
h=8f8e0fd7eb61308914e35d46ad9410727819fae5b3573836aac933cc849262b4
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-42-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-78.jsonl.gz" --pair 42 43 --mask 0 >/tmp/disc78
python -u "$p" verify "$f" "$h" "$s-grouped-78.jsonl.gz" --pair 42 43 --mask 0 --output /tmp/left78.gz >/tmp/ver78
h=$(gzip -dc /tmp/left78.gz|sha256sum|cut -d' ' -f1)
python -u "$p" weighted /tmp/left78.gz "$h" "$s-weighted-78.jsonl.gz" --pair 42 43 --mask 0 >/tmp/wgt78
python -u "$p" verify /tmp/left78.gz "$h" "$s-weighted-78.jsonl.gz" --pair 42 43 --mask 0 --output /tmp/last78.gz >/tmp/end78
if grep -q 'union, maximal 0 0 0 0' /tmp/end78; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-77.json.gz" fad8f3071509a254ce3e787a9b110831b87e4c883627c8e7f068866aa74aa602 78 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --ledger "$s-grouped-78.jsonl.gz" --ledger "$s-weighted-78.jsonl.gz" >/tmp/all78
fi
```

For the formal lower bound, copy the module and expected statement into the pinned project checkout, then run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneReceiverTenRowLowerBound.lean research/statements/PlaneReceiverTenRowLowerBound.txt check`.
