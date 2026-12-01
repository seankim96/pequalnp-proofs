# Checkpoint 135 · L-meta-2625 · OR(14,43)

Starting checkpoint 50aeefe4531217912ff2658408acb175c321dcc9. The latest public export inspected was ('2026-12-01T23:27:13.506Z', [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]). L-meta-2625 remains a conjecture. Inspected 180 fork branches, no open upstream PR by seankim96. #7762 and #8170 are merged with accepted checker feedback and no outstanding requests. No desk lease acquired or modified for this independent case. The desk accepts unit proofs or authorized cuts. One-file fork commit 38447d3cc555fdd0030d9a333e65e0ac00d1e1ad.

## Conditional exclusion

Case 35 with the inherited gate prefix and unmasked third OR(14,43). Exactly 19 AND gates read guard 32, ten ordinary ANDs occur, and the suffix allows at most 19 OR gates. The sixth ordinary AND had 150 distinct remaining products (150 independent, 28 dependent, all dependent products shared, 65 maximal). Grouped discovery with four workers and width four bisected failed groups. Integer replay verified all 24 records. The best recorded suffix OR floor was 20 for 134 products and 21 for 16 products. All exceed the budget. Search and replay had a 900s wall budget. No product needed the weighted fallback (12s limit per objective). A separate 180s CaDiCaL run used the physical prefix with at least 19 guard reads, with its verdict recorded below. The unrestricted 63-gate existence question is still open.

## From signed input comparisons to the project's circuit evaluator

The Lean theorem quantifies over the actual PEqualNP.CircuitLowerBounds.Circuit and a proof of PEqualNP.MetaComplexity.Monotone2. Two input banks have equal length on each row and are ordered coordinatewise in the forward direction for positive rows and the reverse direction for negative rows. Induction on the gate list shows the same signed relation at every wire, including intermediate, reused and out-of-range reads (the project's false default). If that same circuit separates the source bank, it separates the destination bank. The statement allows arbitrary row labels and uses exactly the same circuit in both evaluations. This supplies the justification for moving between test banks, independently of how a hypothetical suffix uses its inputs. The Python audit selects fixed reads per product from its strongest eligible certificate and checks the two input columns row by row across all 52 positive and 468 negative rows; the other input columns can be held equal. This is an instantiation check, not a formalization of the entire certificate-to-cost argument.

Pinned Lean 4.36.0 and Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Used upstream checker at 3e3049930c88022b0abca82a39e71a385b941ef4. ACCEPTED (check): PEqualNP.Research.PlaneSignedCircuitTransport; axioms [propext, Quot.sound]; kernel re-checked 2159 constants. Recomputed 95 manifest source hashes.

```text
group size, passed: [((1, True), 1), ((4, False), 7), ((4, True), 9)]
group size, passed: [((2, True), 14)]
floor histogram [(20, 19), (21, 5)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
records / distinct products / signed row comparisons 24 150 78000
best replayed suffix OR floors [(20, 134), (21, 16)]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(14,43) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case35-h19-14-43-mask0-grouped-135.jsonl.gz [(20, 19), (21, 5)]
case35-h19-14-43-mask0-weighted-135.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (14, 43, 0) 2652 332713 0 0 0
ranks / sha256 11968 4d840cf28377f291d7dc5310b12dd437707f28e73ace1904bf1dc64c59c7aa17
covered / residual / maximal 1637 948 841
mask / distinct / distinct missing / layouts missing 0 969 774 777
mask / distinct / distinct missing / layouts missing 1 897 205 225
mask / distinct / distinct missing / layouts missing 2 669 162 201
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (14, 43, 1) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2651 332287 3 69 3 69 32 444dc5206535c4ab98a77d8d5095243d1bbfbde7709fcd036b1ebfb6322c177a
survivors with marginal but no common-pool coverage 0
```

## Replay

The incremental census authenticated the previous archive digest, aggregate counts and selected successor. The full replay also rechecks historical cases.

```bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-14-43-mask0-postmask-frontier-134.json.gz
h=cadc1ee2002f9741a575db0f6ea6a0612e7b3b578265b7320b84b9b8d19b0ea9
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-14-43-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-135.jsonl.gz" --pair 14 43 --mask 0 >/tmp/disc135
python -u "$p" verify "$f" "$h" "$s-grouped-135.jsonl.gz" --pair 14 43 --mask 0 --output /tmp/left135.gz >/tmp/ver135
h=$(gzip -dc /tmp/left135.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left135.gz "$h" "$s-weighted-135.jsonl.gz" --pair 14 43 --mask 0 >/tmp/wgt135
python -u "$p" verify /tmp/left135.gz "$h" "$s-weighted-135.jsonl.gz" --pair 14 43 --mask 0 --output /tmp/last135.gz >/tmp/end135
OPENBLAS_NUM_THREADS=1 python research/order3_case35_fourteen43_transport.py
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSignedCircuitTransport.lean research/statements/PlaneSignedCircuitTransport.txt check
set -eu
r=research/results
s=$r/case35-h19-14-43-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-134.json.gz" "44ed5a0c725a644e4e90ce5606c3381c152e33939010a62339aa749a29bb16b2" 135 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --skip-empty --ledger "$s-grouped-135.jsonl.gz" --ledger "$s-weighted-135.jsonl.gz" >/tmp/all135
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 14 43 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit135.txt --solver "$CADICAL"
```

Uncompressed SHA-256

```text
501ab43c56de5de3fccadd343881fa07bb5260e3e966a0b5eef33c14ab35fd29  case35-h19-14-43-mask0-grouped-135.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-14-43-mask0-weighted-135.jsonl.gz
444dc5206535c4ab98a77d8d5095243d1bbfbde7709fcd036b1ebfb6322c177a  case35-h19-14-43-mask1-postmask-frontier-135.json.gz
4d840cf28377f291d7dc5310b12dd437707f28e73ace1904bf1dc64c59c7aa17  case35-h19-postmask-ranks-135.json.gz
```
