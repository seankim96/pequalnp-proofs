# Grant 1584, independent OR exchange and second rank 72

L-meta-2625, case 35. Starting point: fork commit `4b34dd75914232403b15bad733fa4b335c67d13b`. The project map `data/map/overview.114d37dd0d77.json` (2026-12-03 10:07 UTC) lists the unit as conjectural; the desk returned `not_open / set_aside`. The account had 219 fork heads and no open upstream PRs. Upstream PRs #7762 and #8170 are merged with an accepted intake verdict and no requested changes. No lease was acquired, renewed or released. This work does not settle the unrestricted 63-gate problem.

## Case and independent OR exchange

The 17-gate prefix leaves 43 wires. With exactly 19 total guard reads, the remaining 46 gates permit 17 guard-reading ANDs, 10 other ANDs and 19 ORs. The relaxation allows any number of ANDs and arbitrary sharing. Prepay first OR representative 1584 and grant a second OR. The resulting bank has 45 wires and can spend at most 17 further ORs.

First grant 1584 is exactly wire 13 OR wire 42 on all 520 tests. For 264 of the 444 outstanding second-OR ranks, the second wire is exactly a previously excluded first-OR representative on all 52 positive and 468 negative rows. Put that representative first, then compute wire 13 OR wire 42. After interchanging input slots 43 and 44 in the suffix, a putative completion would yield a completion of the previously excluded first representative with at most 18 further ORs. All 264 mappings compare actual row bits. Donors are taken only from the previous checkpoint's excluded first-OR set.

`PlaneCommutePreloadedOr` proves this relabelling step for the native Lean circuit model, for any prefix width and any two valid prefix operands. The transformed circuit preserves monotone fan-in two, adds exactly one gate and one OR, and agrees on every input. This includes non-last outputs, arbitrary repeated uses, constants and out-of-range reads. The kernel checked the structural transformation; the 264 applications use the finite ledger. The first checker process ended with exit 137, without a verdict. Its isolated retry returned **ACCEPTED (check)**, rechecking 2,168 constants using propext and Quot.sound. The one research hash and all 94 definition hashes matched the source and upstream base.

[One-file exchange comparison](https://github.com/open-goat/pequalnp-proofs/compare/2564e28ef312db7a679c4519a98cf378a6e20eac...seankim96:research/l-meta-2625-preloaded-or-exchange). Commit `a0a7934f6b1d75d82418181fc7aaf43ba5c73288`.

## Rank 72: full tests versus a six-negative projection

For the first previously unresolved rank, the all-row primary search and raw-conjunction replay give the same frontier sizes 205, 168, 0 after one, two and three additional ORs. Both computations allowed four levels and 30 seconds per pass. The empty frontier excludes rank 72 in the relaxed model by numerical enumeration. The ledger stores both vectors and its full 520-bit truth column.

A small projection gives a different answer. Fix the 52 positives and negative rows 46, 104, 106, 198, 199 and 224. The exact OR requirement here is 17. For the lower bound, pivot 46 obstructs every pair of the 18 packed positives, so an initial conjunction false on that pivot covers at most one. Pulling the output back through each additional binary OR raises the required cover size by at most one. The native circuit simulation accounts for arbitrary fan-out. For attainability, an explicit native circuit has 17 ORs and 3 ANDs. It rejects precisely those six negative rows out of 468. It accepts the other 462, so it is only a witness for the projection. The membership and gate-count audit reconstructs its inputs, 153 pair conditions and all gate outputs from the parent archive. The 12-seed greedy search for an 18-term cover had a 60-second wall limit and finished. These six rows are one example, without a maximality claim.

The pinned Lean 4.36.0 repository checker returned **ACCEPTED (check)** for `PlaneGrant1584Rank72ExactOr`. The kernel rechecked 2,260 constants using propext, Quot.sound and Classical.choice. All 94 definition hashes matched the upstream commit and the research module hash matched the submitted bytes. Earlier runs of the direct evaluation proof ended at exit 137 without a verdict. The accepted file establishes each gate transition separately, then evaluates the smaller output expression on the 58 rows. The independent full-table witness audit and all three case-35 regression tests passed.

[One-file exact minimum comparison](https://github.com/open-goat/pequalnp-proofs/compare/2564e28ef312db7a679c4519a98cf378a6e20eac...seankim96:research/l-meta-2625-rank72-exact-or). Commit `ae2fbd6ac29fd2b2c58c28f9b591b530b28b0d78`.

## Updated second-OR frontier

Among the 444 ranks open at the previous checkpoint, the independent-OR exchange covers 264. Two numerical searches with independent replays exclude 73 distinct ranks, three of which are also exchanges. Four more ranks (1492, 1493, 1543 and 1546) reduce to excluded projected donors by substituting a conjunction of bank wires. Each substitution is checked on all 52 positives and the donor’s 80 selected negatives. It dominates the original wire on positives and is bounded by it on the selected negatives. Monotonicity of every suffix gate preserves these inequalities. Thus 338 ranks are newly excluded, leaving 106 of the 2,907 second choices. The first three unresolved ranks under 1584 are **539, 545 and 605**. The outer frontier still has 168 first-OR representatives.

| Negative rows | Ranks tested | Depth | Limit per pass | Replayed exclusions | Nonempty frontier at depth limit | UNKNOWN |
|---|---:|---:|---:|---:|---:|---:|
| 468 | 40 | 4 | 30 s | 27 | 0 | 13 |
| 16 | 28 | 3 | 20 s | 0 | 16 | 12 |
| 80 | 48 | 4 | 24 s | 46 | 0 | 2 |

Every run retained all 52 positives. Negative projections used the largest initial cover numbers, breaking ties by row number. The 80-row replays computed the cover number by explicitly branching on added pivot-false wires. Ranks 539 and 545 timed out during replay. A separate pilot grouped 12 candidate second wires per proposed group, with 13 groups, depth four and an 18-second limit per pass. The first worker ended with exit 137 before completing a group. All timeouts and this interrupted pilot count as UNKNOWN for those runs.

The machine-readable ledger `research/results/case35-grant1584-exchange-170.json.gz` contains the prior archive checksum, donor ranks, negative row indices, both sets of frontier counts for completed exclusions, the projection witness and the full list of unresolved second ranks. To start at the next rank:

```sh
OPENBLAS_NUM_THREADS=1 python research/order3_case35_second_or_batch.py --checkpoint research/results/case35-grant1584-exchange-170.json.gz --limit 1 --workers 1 --seconds 120 --depth 4
```

## Reproduction

Run from the repository root. The checker accepts the attached researcher statements, separately from a desk verdict. Each proof branch adds one Lean file to upstream commit `2564e28ef312db7a679c4519a98cf378a6e20eac`.

```sh
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCommutePreloadedOr.lean research/statements/PlaneCommutePreloadedOr.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGrant1584Rank72ExactOr.lean research/statements/PlaneGrant1584Rank72ExactOr.txt check
export OPENBLAS_NUM_THREADS=1
python research/order3_case35_grant1584_exchange.py --audit-ledger research/results/case35-grant1584-exchange-170.json.gz
python research/order3_case35_rank72_projection.py
python research/order3_case35_grant1584_exchange.py --exchange-only
python research/order3_case35_second_or_batch.py --limit 40 --workers 2 --seconds 30 --depth 4 > full.jsonl
python research/order3_case35_grant1584_exchange.py --prior-logs full.jsonl --limit 28 --workers 3 --seconds 20 --depth 3 --row-count 16 > small.jsonl
python research/order3_case35_grant1584_exchange.py --prior-logs full.jsonl --limit 48 --workers 3 --seconds 24 --depth 4 --row-count 80 --residual-replay > projected.jsonl
```
