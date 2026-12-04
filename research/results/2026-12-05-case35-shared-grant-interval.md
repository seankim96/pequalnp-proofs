# L-meta-2625 — Shared-wire substitution and the OR(30,31) branch

Resumed from `735146756cdc018ca98e77ca0d5d1a6a1a251387`. The public maps generated at 19:24 and 19:45 UTC on 2026-12-04 both listed L-meta-2625 as a conjecture. The standard desk returned no lease for this unit. The account had no open upstream PR. PRs #7762 and #8170 were merged with no changes requested.

## What Lean checked

Consider a fixed list of positive and negative rows, an arbitrary bank of Boolean signals, a list of targets, and one candidate shared wire. Each target must be replaceable by a nonempty conjunction that is at least as large on positives and at most as large on negatives. For each target, keep all base factors that are true wherever that target is true on a positive row. If those factors already suffice, there is no requirement on the shared wire. Otherwise the shared wire must be true at every positive row where the target is true, and must be false on every target-false negative on which all eligible factors are true. Simultaneous substitution exists **if and only if** the same wire meets all of these requirements. The theorem includes the empty-bank case and does not assume distinct rows.

The pinned Lean 4.36.0 checker returned **ACCEPTED (check)** for `PEqualNP.Research.PlaneSharedGrantInterval`. The kernel rechecked 2,148 constants. All 94 upstream definition-module hashes and the proof source matched the checker manifest. The one-file fork branch was fetched back and compared byte for byte against the checked file. The project desk did not offer this unit as a cut. The supporting theorem is available in a [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/43a7404d8312ff4889224a2d34a172cd6d9062ab...seankim96:research/l-meta-2625-shared-grant-interval).

## Case and continuation census

The 17-gate Case 35 prefix and 19 total guard reads are fixed. The remaining allocation is 20 OR gates, 17 guard-reading ANDs and nine other ANDs. Each of the first two OR operands is taken from the prepared bank, optionally masked with guard 32. After the second OR the search allows free conjunctions and arbitrary sharing. All tests use the original 52 positive and 468 negative rows.

The first OR is rank 3, the word `0xf` obtained from (30,31). Ranks are zero based, local to their parent, in ascending order of the distinct truth columns. Of 2,516 possible second ORs, the single-pivot and joint-pivot cover checks initially excluded 2,264. Continuations were then examined at 40 of the 252 survivors. The following counts refer to candidate edges in this search tree.

| Next OR | Nodes completed | Candidate choices | Survivors returned | UNKNOWN nodes |
| --- | ---: | ---: | ---: | ---: |
| Third | 40 | 165,677 | 1,151 | 0 |
| Fourth | 707 | 2,989,312 | 391 | 0 |
| Fifth | 391 | 1,746,406 | 0 | 0 |

After combining all ledgers and applying signed substitutions from excluded second ranks, **202 of 2,516 second roots remain**. Of the 252 survivors of the first pass, 50 were excluded, including 11 by substitution. The first unfinished path after first OR 3 is `[596]`. The complete list of pending paths and hashes of the input ledgers are in `case35-first3-frontier-204.json`. Among these open roots, 177 representatives suffice. Each of the 25 other roots has a direct nonempty-conjunction substitution into a representative, with all 520 signed comparisons replayed. These are conditional transfers and remain in the open-root count. The first pending path among the representatives is `[596]`. For second rank 29, OR(42,43) (word `0x20002408000f`), 444 of 4,027 third choices survived. These generated 1,854,296 fourth choices, of which 352 survived. None of their 1,569,956 fifth choices survived. This exhausts the second-rank-29 subtree.

Second ranks 29 and 391 have identical values on all 52 positives (eight ones). Rank 29 is false on every negative, whereas rank 391 is true on 126 negatives. Rank 29 therefore dominates rank 391 directly. The frontier records rank 29 as the donor excluding second ranks 391, 772 and 793.

## Shared-wire census across first ranks

The earlier checkpoint reduced the first OR to 964 representatives. For every second column under each representative, this run tested the two target columns jointly. Signed substitution preserves a separator by monotonicity and unrestricted sharing after the second OR.

| First applicable substitution | Ordered pairs | Consequence |
| --- | ---: | --- |
| One shared canonical OR | 1,307,110 | One OR supplies both targets up to free meets. With the remaining 18 ORs this would contradict the previous 19-OR exclusion. |
| Closed first rank 556 and one of its second ORs | 1,007 | A separator would lift to a previously excluded second root of rank 556 with the same 18 remaining ORs. |
| Strictly earlier representative | 589,888 | Conditional transfer. Use the earlier OR first, the original first OR second, then free meets. This requires ruling out the relaxed continuation at the donor. |
| No donor from these searches | 561,612 | Open under this test. Independent cover tests can exclude some of these pairs. |

There were 2,459,617 ordered pairs in total. The two closed donor banks had 3,954 and 2,515 choices respectively. Classification takes the first applicable category, then the least donor index. A successful substitution reconstructs the nonempty conjunction and checks its signed inequality on all 520 bits. Every first-rank ledger stores a SHA-256 digest of its ordered classifications and witnesses. The global counts overlap the rank-3 cover census above and cannot be added to those exclusions.

## Budgets and replay

The global scan had a 600-second wall limit. The initial second-rank census had 300 seconds. Each continuation node had 120 seconds. Expired nodes receive UNKNOWN and stay pending until a completed replay or a separate exclusion. The searches here used finite mask and exact cover enumeration. The concrete counts are computational checks. Only the shared-wire equivalence received a Lean verdict. The unrestricted 63-gate lower bound remains open.

The second-rank census reproduced the stored ledger byte for byte. An independent scalar donor scan reproduced all classifications and the exact ordered witness hashes at first ranks 3, 1640 and 2447 (7,652 pairs). All six Case 35 regression tests passed, including exhaustive comparison against every nonempty meet in 1,024 small shared-wire instances. The generalized frontier assembler also reproduced the previous fixed-first frontier byte for byte from the original ledger order.

From the research checkout, use these commands to replay the counts and checker.

```sh
p=research/results
timeout 300 python research/order3_case35_first_rank_seconds.py 3 | cmp - "$p/case35-first3-seconds-204.json"
timeout 600 python research/order3_case35_shared_grant_menu.py "$p/case35-twenty-or-first-frontier-203.json" | cmp - "$p/case35-shared-menu-204.json"
python research/order3_case35_shared_menu_replay.py "$p/case35-shared-menu-204.json" 3 1640 2447
python research/order3_case35_continuation_frontier.py "$p/case35-first3-seconds-204.json" "$p/case35-first3-thirds-204.json" "$p/case35-first3-fourths-204.json" "$p/case35-first3-root29-fourths-204.json" "$p/case35-first3-small-fourths-204.json" "$p/case35-first3-fifths-204.json" "$p/case35-first3-root29-fifths-204.json" "$p/case35-first3-small-fifths-204.json" "$p/case35-first3-root29-last-fifths-204.json" | cmp - "$p/case35-first3-frontier-204.json"
python research/order3_case35_second_representatives.py "$p/case35-first3-frontier-204.json" | cmp - "$p/case35-first3-representatives-204.json"
PYTHONPATH=research python - <<'CHECK'
import json
from pathlib import Path
from order3_case35_twenty_or_continuations import batch
base = Path('research/results')
frontier = json.loads((base/'case35-first3-frontier-204.json').read_bytes())
for name in frontier['input_sha256']:
    stage = json.loads((base/name).read_bytes())
    if 'jobs' in stage:
        paths = [j['path'] for j in stage['jobs']]
        assert batch(paths, seconds=stage['seconds_per_node'], workers=stage['workers'],
                     first_rank=stage['first_rank']) == stage['jobs']
CHECK
PYTHONPATH=research python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneSharedGrantInterval.lean research/statements/PlaneSharedGrantInterval.txt check
```
