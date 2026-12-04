# L-meta-2625 · Case 35 · First OR 1889

The 14:23 KST snapshot on December 4 still classified the unrestricted 63-gate existence question as a conjecture. The desk listed three live reductions and returned a null gap (“not open”) for the exact unit. No lease was issued. Starting fork commit: `61a188333fadc741568a6ff58c712874021f0a65`. We checked 240 fork heads, including prepared contribution branches. The account had zero open upstream PRs. Both #7762 and #8170 were merged with accepted checks and no outstanding change requests.

## Fixed branch and numerical verdict

The 17-gate prefix exposes 43 wires. The 46-gate suffix allows 19 ORs, 17 guard-reading ANDs, 10 other ANDs and 19 guard reads. Free conjunctions and sharing relax the search. First grant 1889 equals w14 OR (w1 AND w18). This exposes 44 wires. At each of the negative rows 46, 377 and 379 it takes 19 pivot-false terms to cover the 52 positives before the second grant.

Charging a second OR leaves 17 ORs. At each negative requiring exactly 18 terms all 17 must be false, so the tight rows jointly require a clean cover of at most 18 terms. For 2,830 of the 2,831 maximal second choices the exact joint minimum ranges from 25 to 44 terms. Each of those choices has a packing certificate; 33 shared certificates also suffice. The last choice, rank 406, equals the already excluded first grant 1584 on all 520 tests. The operands of grant 1889 are available from the original bank, so one may exchange the grants. Numerical verdict: first rank 1889 excluded. Of the first representatives, 148 remain, starting with 1896. The unrestricted verdict remains open.

## Three negatives force a second AND

Take the whole positive set and negative rows a=46, b=379, c=377. For the edges ab, bc and ca select positive rows 51, 11 and 11, respectively. Each selected positive's true coordinates are contained in the union of the endpoints' true coordinates. The same positive may serve two edges.

The general Lean triangle theorem proves that any separating monotone fan-in-two circuit needs at least two ANDs under these edge conditions. Before any AND, every OR preserves every edge condition wire by wire. At the first AND, two of the three negative assignments agree on its first operand. For that pair the implication is preserved through the AND: if both first operands are false the selected positive cannot activate it, and if both are true the second operand supplies the implication. The proof also handles zero or one operand and default-false reads. Without another AND the surviving edge condition propagates to the output and contradicts separation.

A separate 19-positive packing at negative 46 requires at least 18 ORs. The costs add: at least 20 total gates. The Lean theorem checks a matching native circuit with two ANDs computing w11 AND w15 and w12 AND w25. A binary OR chain joins their outputs to 17 original columns. This circuit evaluates correctly on all 55 selected rows. Testing its word on the full benchmark finds that it rejects exactly the three chosen negatives out of 468.

Thus this projection requires exactly 20 additional gates, including 18 ORs and two ANDs. It fits the remaining OR allowance after the first grant. The full branch exclusion relies on additional negative rows.

## Reuse

The witness circuit ignores the grant input. On the 148 remaining first ranks, direct checks of this same triangle give the two-AND lower bound on 144. On 20 of those ranks the same 19-positive packing also survives, so the projected 20-gate optimum transfers. The ledger lists all ranks covered by each test, including rank 1889 itself. Only the rank-1889 concrete instance and the general triangle theorem are formally checked in this file; the additional rank memberships are computational checks. A failed transfer test leaves the bound undetermined by this certificate.

## Reproduction

Residual cover DP used four workers, batches of 12 and no timeout. Each packing search was limited to 20,000 nodes. The constructive search minimized term count then AND cost among conjunctions of at most three inputs; a clean conjunction can be weakened to one false factor per selected negative. The explicit native witness and the mathematical lower bounds independently verify optimality. Projected depth-four jobs (20 seconds per traversal) and raw replay jobs (120 seconds per job) were unnecessary. No solver timed out.

```sh
python research/order3_case35_grant1599_completion.py --checkpoint research/results/case35-grant1889-complete-190.json.gz --recompute --raw-replay
python -m unittest discover -s research -p 'test_order3_case35_*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1889TriangleOptimum.lean research/statements/PlaneGrant1889TriangleOptimum.txt check
```

Full numerical replay returned 2,830 residual exclusions, one exchange and zero projected jobs. Three regression tests passed. Pinned Lean 4.36.0 and the repository checker returned **ACCEPTED (check)** for the 20-gate optimum, including its triangle lemma. The kernel re-checked 2,281 constants. Hashes matched the research file and 94 upstream definition modules at `1f94f2c2f48ce482b56711356ccb1b9e07937a06`. The [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/1f94f2c2f48ce482b56711356ccb1b9e07937a06...seankim96:research/l-meta-2625-grant1889-triangle-optimum) holds the checked contribution at `125fe7b5006f2e7e544af5da6eb3aa9d175bd4fa`. No upstream PR was opened for the restricted projection.
