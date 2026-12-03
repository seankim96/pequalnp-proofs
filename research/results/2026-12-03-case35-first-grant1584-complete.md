# Case 35, first OR representative 1584

L-meta-2625. On 3 December 2026 the [11:34 UTC map](https://data.pequalnp.com/data/map/overview.618694404e7d.json) marked the assignment conjectural. The desk returned `not_open / set_aside`. No lease was taken. Upstream #7762 and #8170 are merged, each with accepted intake and no requested changes. The contributor had no open upstream PR and the fork had 221 branch heads at entry. The parent checkpoint is `73cc267abb4e8076f4d7f4e0030ab1f3052ebcd5`.

## Numerical exclusion

Case 35 fixes a 17-gate prefix and 19 guard reads in total. The 46-gate suffix budgets 17 guard-reading ANDs, 10 ordinary ANDs and 19 ORs. Allow unlimited AND gates and sharing. Grant 1584 is wire 13 OR wire 42. The minimum cover at negative row 46 is 18, so an AND-only completion is impossible even before granting the second OR. After the two grants at most 17 ORs remain. The prior two checkpoints excluded 2,463 and 338 of 2,907 maximal second ORs, respectively.

For each of the remaining 106, retain all 52 positives and the 48 negatives with greatest individual initial cover numbers, tie-broken by row index. The primary search and independent replay each had 24 seconds per representative, depth cap 4, four workers. Both reached zero with identical frontiers at depth two for 83 ranks and at depth three for 23. Any circuit meeting all 468 negatives must meet the selected 48. This completes the **numerical exclusion of first representative 1584**. There remain 167 first representatives, starting at 1599. Unrestricted 63-gate existence remains open.

The former timeouts 539 and 545 each gave 2570, 3874, 0. A third replay enumerated the raw simultaneous-cover choices without factorization on each retained set with a separate 90-second cap and confirmed both vectors. All row identifiers and intermediate counts are in `case35-grant1584-complete-171.json.gz`. No solver timeout was used to close a rank.

## Signed envelopes of possible grants

On a positive row give the synthetic wire the disjunction of all member wires. On a negative row give it their conjunction. A successful continuation from any single member remains successful with the same gates, wiring and output on the synthetic grant. The per-gate proof works in the project's native `Circuit.eval`, including empty fan-in and out-of-range wire reads. The lemma allows arbitrary families, row labels and prefix values. The numerical exclusion above uses individual projected searches.

Additional group experiments used the nearest words in 520-bit Hamming distance, ties by rank, starting with the least unused rank. Groups of up to eight used 48 negatives, depth 4 and 30 seconds per pass (UNKNOWN 14). Thirteen timed out and one reached its memory cap. The first sixteen pairs used 36 negatives, depth 4 and 18 seconds per pass (EXCLUDED 6, UNKNOWN 10). For example, the optimistic grant for ranks 605 and 711 was excluded by both traversals with frontiers 2350, 3406, 0. The ledger also records projected envelopes equal to an already excluded donor on its projection. Group counts add no further individual exclusions. Both group batches used three workers with an 850 MiB per-worker address-space cap.

## Reproduce

Run from the cumulative branch root with `OPENBLAS_NUM_THREADS=1`. Use the parent checkpoint as the input to the searches.

```sh
p=research/results/case35-grant1584-exchange-170.json.gz
python research/order3_case35_grant1584_exchange.py --checkpoint "$p" --limit 106 --row-count 48 --workers 4 --depth 4 --seconds 24 --residual-replay
python research/order3_case35_signed_grant_groups.py --size 8 --limit 14 --rows 48 --seconds 30
python research/order3_case35_signed_grant_groups.py --size 2 --limit 16 --rows 36 --seconds 18
python research/order3_case35_signed_grant_groups.py --audit research/results/case35-grant1584-complete-171.json.gz
python -m unittest discover -s research -p 'test_order3_case35_*.py'
```

The audit validates the ledger against the parent, reconstructs the eligible ranks and signed hulls and checks that only completed replayed exclusions were used. Timings can vary. The next first-rank search can load the new ledger via `order3_case35_first_or_batch.py`.

## Lean result and availability

The repository checker returned **ACCEPTED (check)** for `PlaneSignedGrantEnvelope` against its research statement on pinned Lean 4.36.0. The kernel rechecked 2,161 constants with propext, Quot.sound and Classical.choice. All 94 definition hashes matched upstream `eaf2b579682f98e75967d7b90db92ad177346fa8`, and the research-module hash matched the published file. The first attempt encountered missing Mathlib artifacts and ended without a verdict. After restoring the complete pinned cache the checker passed.

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSignedGrantEnvelope.lean research/statements/PlaneSignedGrantEnvelope.txt check
```

[Single-file proof comparison](https://github.com/open-goat/pequalnp-proofs/compare/eaf2b579682f98e75967d7b90db92ad177346fa8...seankim96:research/l-meta-2625-signed-grant-envelope), commit `c70a92b74a94b5ec6b72e6a071d55f316f019ab4`. This proves the envelope transfer rule for arbitrary families. The 106 numerical exclusions are recorded separately. The desk has set this unit aside and the lemma does not establish its complete statement, so it has no upstream PR.
