# L-meta-2625 · Two-pivot packing certificates below (9,464,2514)

Research parent `fb9042972efa9578a4a58327673ae4f97744a789`. The project map listed L-meta-2625 as a conjecture. The desk returned no free lease for the target. Both previously submitted PRs, #7762 and #8170, were merged with ACCEPTED checker comments and no outstanding review comments. No other upstream PR was open for this handle. [Project map](https://data.pequalnp.com/data/map/program/meta_complexity.046f7131e125.json)

## The physical branch

Case 35 fixes 17 gates and exactly 19 guard reads in the entire circuit. The proposed suffix allows 20 ORs, 17 guard-reading ANDs and 9 ordinary ANDs. Its first two ORs have guard-maskable inputs. Later ORs may take any nonempty conjunctions of currently available columns, with arbitrary sharing. There are 52 positive and 468 negative tests. The first three OR ranks are (9,464,2514), with outputs (wire 19 AND wire 32) OR wire 31, wire 22 OR wire 42, and wire 12 OR wire 13, respectively.

The direct cover computation retained only fourth rank 3535 (wire 5 OR wire 10) among 4,192 ordered envelopes, then rejected all 4,457 fifth envelopes. An independent replay reconstructed the bank from the raw inputs and 17 gates, matched both ordered menu digests and recomputed the exact survivors. The per-node allowance was 150 seconds. Raw-row replay had a separate 300-second allowance.

## Packing certificates and arbitrary operands

The fourth menu has 48 explicit certificates covering 4,191 outputs (11 single-pivot and 37 paired). The fifth menu has 43 covering all 4,457 (11 single and 32 paired). At the fifth gate, 3,994 candidates already admit a certificate with just negatives 41 and 44. The other 463 fail this particular certificate search. Certificates contain pivot and positive-row indices. Their replay verifies every packed pair against the actual output bit. The full certificate search allowed 10,000 nodes per clique search and 240 seconds for each stage. Neither stage reported UNKNOWN. Certificate-only replay had 120 seconds per stage.

For a single pivot, each pair of packed positives agrees only on inputs contained in that negative. Thus a packing of size k requires at least k−1 ORs. For two pivots, two individual packings of size k force every OR output false on both negatives if the suffix has only k−1 ORs. A joint packing of size k+1 then contradicts their common signature. The packing test allows every monotone binary tail over the fixed prepared wires.

A separate CNF encoding assigns inclusion bits to *both* conjunction operands on the entire existing wire bank. Each operand is nonempty. On a given input row it is true precisely when all selected wires are true. For each recorded certificate the CNF requires at least one packed pair to lose all its covering negatives after the added OR. The fourth-gate query also requires the new column to escape signed domination by rank 3535. Domination means that the replacement is at least as large on positives and at most as large on negatives. Replacing an output this way preserves separation by a monotone suffix.

| CNF query | Variables | Clauses | CaDiCaL verdict | Replay |
| --- | ---: | ---: | --- | --- |
| Fourth OR evades all 48 certificates and escapes domination | 5,564 | 57,155 | UNSAT | Lean Std LRAT check passed |
| Fifth OR after 3535 evades all 43 certificates | 4,827 | 54,338 | UNSAT | Lean Std LRAT check passed |
| Fourth OR fixed to rank 3535, with all 48 evasion conditions | 5,564 | 57,674 | SAT | Full assignment satisfied every clause |

CaDiCaL 2.1.2 from the pinned distribution had 180 seconds per query. The LRAT verifier had 90 seconds per proof. The SAT control confirms that the first query's domination condition matters. The CNF and LRAT hashes are in `case35-first9-r464-sat-214.json`. The results cover the two constrained OR stages at this selected prefix. The CNF interpretation and the transfer from the physical circuit to the Case 35 search are outside the Lean theorem below.

## A checked circuit lower bound

`PlaneCase35Fifth196CircuitBound` starts from the raw 26 input bits, evaluates the fixed 17 gates, then provides the five explicitly specified OR columns. Its fifth column is (wire 2 AND wire 15) OR (wire 4 AND wire 17). It proves that any binary monotone circuit accepting all 52 specified positives and rejecting raw inputs 1102401 and 1202752 needs **at least 16 more OR gates**. This branch only has 15. The two 16-row packings and joint 17-row packing discharge the bound. The project checker checked that theorem with Lean 4.36.0. The initial verifier process exited 137 without a verdict. The accepted file splits the finite checks.

```
manifest 1 94 66e3b90b8b51682c0c683d5cbcd182bff077b4fc39f1b68a235c48f56f69a627
ACCEPTED (check): PEqualNP.Research.PlaneCase35Fifth196CircuitBound; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2263 constants
```

The verifier, checker entry point, memory checker, definitions and pinned toolchain were matched to upstream `ac7190ab285e02ff2202faf065aa4f2a6b8dcf45`. The unrestricted 63-gate claim remains open. The desk did not issue a lease or open this auxiliary theorem to upstream intake. [One-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/ac7190ab285e02ff2202faf065aa4f2a6b8dcf45...seankim96:research/l-meta-2625-fifth196-circuit-bound)

## Remaining work

All 846 representative third paths for first rank 9 were processed, with 150 seconds per node and eight workers per batch. Each output file records its parent digest. A timed-out node is UNKNOWN and remains open. Each stage/batch also had one node sampled for recomputation. Frontier replay reported:

```
remaining 0 0 []
global 3 [9, 864, 1232] 1123 959 164
fourths 846 3655665 161 0
fifths 161 729426 0 0
```

The global first-OR frontier now has 1,123 ranks, 959 representatives and 164 conditional substitutions. For the next first rank 10, 230 of 2,508 second outputs passed the screen; 209 are representatives. Resume at **(10,61)**, enumerating the third OR. No conclusion about an unrestricted 63-gate circuit follows from closing first rank 9 in this physical case.

## Reproduce

From the research checkout, with the pinned Lean bin directory on PATH:

```sh
p=research/results
timeout 300 python research/order3_case35_first9_rank464_replay.py | cmp - "$p/case35-first9-r464-replay-214.json"
for stage in fourth fifth; do
  python research/order3_case35_first9_rank464_packings.py --audit "$p/case35-first9-$stage-packs-214.json"
done
for k in 4 5; do
  python research/order3_case35_rank464_cnf.py "$k" >"/tmp/c35-$k.cnf"
  rc=0
  timeout 180 cadical -q --lrat "/tmp/c35-$k.cnf" "/tmp/c35-$k.lrat" || rc=$?
  test "$rc" -eq 20 || exit 1
  timeout 90 lean --run research/CheckCase35LRAT.lean "/tmp/c35-$k.cnf" "/tmp/c35-$k.lrat" || exit 1
done
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Fifth196CircuitBound.lean research/statements/PlaneCase35Fifth196CircuitBound.txt check
```
