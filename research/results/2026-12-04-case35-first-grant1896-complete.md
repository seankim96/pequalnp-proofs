# L-meta-2625 · Case 35 · First OR 1896

At 15:26 KST on December 4 the public desk classified unrestricted 63-gate existence as a conjecture. The exact unit returned no lease (“not open”) and listed three live reductions. The account had zero open upstream PRs. Both #7762 and #8170 were merged with accepted checks and no outstanding review changes. The fork had 241 branch heads at the start of the session. The research parent was `fc67913dd0f962308d64ba6bf4d9d89761da1cc2`.

## Fixed branch

Use the 17-gate prefix of case 35, 19 guard reads, 19 suffix ORs, 17 guard-reading suffix ANDs and 10 other suffix ANDs. The 43-wire bank uses all 52 positive and 468 negative tests. In the relaxed search, conjunctions and fan-out are free. The first OR grant 1896 has the value w14 OR (w8 AND w20). Before the second OR, each of the negative rows 377 and 379 individually needs 19 false terms to cover the positives.

After charging the second OR, the allowance is 17 ORs. At a pivot requiring 18 false terms every remaining OR must be false. Thus all such tight pivots together need a clean cover by at most 18 terms. Among 2,905 maximal second grants, 2,904 have minimum joint cost between 27 and 45, inclusive. The ledger stores a packing certificate for each; 11 shared certificates suffice. Second rank 410 equals the already excluded first rank 1584 on all 520 tests. First grant 1896 can be rebuilt using original wires, so exchanging the grants excludes this last rank as well.

**Numerical verdict:** first OR rank 1896 excluded in this branch. Of the previously unresolved 148 first ranks, 147 remain, beginning at 1897. The unrestricted question remains open.

## Negative cliques and AND counts

For any monotone circuit of fan-in at most two, let a pair of negative rows be adjacent if their coordinatewise union contains the true inputs of some accepted positive. For a clique of size m, a circuit with k AND gates must satisfy m ≤ 2^k. The Lean proof colors each negative row by one bit per AND gate. The bit is the value of its first operand. OR operations preserve coordinatewise domination by a pair of rows. At an AND where the pair agrees on the chosen bit, the domination also survives. An accepted positive dominated initially by a same-colored pair would remain dominated at the output, contradicting that both endpoints evaluate to false. The proof covers empty and single-input gates as well as shared intermediate outputs.

On the original 26 inputs all 468 negatives form a clique. Direct testing covers all 109,278 unordered pairs. This recovers the nine-AND necessary condition; the fork already contains a stronger instance-specific theorem in `PlaneNineAndOperands`. On the 44-wire bank for rank 1896 a 214-row certificate gives a suffix floor of eight ANDs. A single 148-row certificate survives each of the 148 first ranks pending at the start of the session, including every one of the 147 ranks left. The edge witness may vary with the rank. These numbers give witnessed clique sizes, without a clique-optimality claim.

The theorem is checked in Lean for arbitrary input width and clique size. The concrete row certificates are independently replayed in Python. The AND floors alone do not exclude a 63-gate circuit.

## Reproduction

The exact residual cover DP used four workers, batches of 12 and no timeout. Each pivot packing search allowed 20,000 nodes. No projected or raw solver jobs remained after the exchange. Their configured budgets were 20 seconds per projected traversal and 120 seconds per raw replay, with timeout recorded as UNKNOWN. Clique discovery used 250 deterministic greedy restarts per graph (seed 191), with no exact maximum-clique search. Verification constructs the set of all possible partners for each row by intersecting the coordinate columns that its positive witness still needs.

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1896-complete-191.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneNegativeCliqueAndBound.lean research/statements/PlaneNegativeCliqueAndBound.txt check
```

The full numerical replay returned 2,904 residual exclusions, one exchange and zero projected jobs. All three regression tests passed.

Pinned Lean 4.36.0 and the repository checker returned **ACCEPTED (check)** for the general clique theorem. The kernel re-checked 2,172 constants. Manifest hashes matched the research file and 94 upstream definition modules at `d4d33d196156a3d70a5d5ee2e6f3d25647ebadbf`. The checked [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/d4d33d196156a3d70a5d5ee2e6f3d25647ebadbf...seankim96:research/l-meta-2625-negative-clique-and-bound) points to fork commit `fc1f71da2c6f62d967ff219d4a3317d6357d5f83`. This supporting lemma has its own statement and the desk already lists three live reductions. No upstream PR or lease release was recorded.
