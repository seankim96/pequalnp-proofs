# Checkpoint 154 · L-meta-2625 · third-OR packings in case 35

Resume from fork commit 5faee0c58b7fd7eba84c6bdc6fa7ee3942da5f11 (checkpoint 153). The [project map](https://data.pequalnp.com/data/map/overview.1731dbc0b12f.json) generated 2026-12-02T19:16:55.265Z marks L-meta-2625 conjectural. The step is set aside with three live cuts and zero open PRs for the unit. No lease was taken. Checked 200 fork heads. The account had no open upstream PRs. #7762 and #8170 are merged. Upstream base ab703ead8412e02c5d6d4d921dd4c256609cae1d. See the [one-file comparison](https://github.com/open-goat/pequalnp-proofs/compare/ab703ead8412e02c5d6d4d921dd4c256609cae1d...seankim96:research/l-meta-2625-third-or-packing) for the checked research lemma at d7ccb40c96729c44c4b5ff2238205d3ccecd62e3.

## Fixed branch and OR budget

Keep the first 17 physical gates of case 35. In its 63-gate, exactly-19-guard-reads branch, the suffix budgets are ten ordinary ANDs and nineteen ORs. Ignore guard reads when naming suffix positions. Operations one and two are AND(3,15) and OR(12,42). Operation three is an OR of two earlier wires with optional input masks by wire 32. Its output is z. Two of the nineteen suffix ORs have been spent. At most seventeen remain. Subsequent guard reads may be interleaved arbitrarily.

## A pivot before the fourth operation

The 520-bit bank records 52 incident inputs followed by 468 false inputs. It contains the 45 wires after the fixed AND and OR, plus a free guard-masked copy of each. Supplying all these copies only helps a separator. A mask of z can be computed immediately by a free-in-OR-cost AND. Thus every physical continuation embeds in the list-gate model by reindexing wires, inserting ANDs as needed and keeping its OR count.

There are six lists of nineteen positive rows, each paired with negative row 46 or 198 (zero based). At its negative row every false wire in the initial bank hits at most one listed positive. If z is true there or hits at most one listed positive, the augmented bank still satisfies this condition. Tracing the output backwards at a false pivot, an AND needs at most one false parent. Only a false OR can increase the number of tracked wires, by at most one, even with fanout. Reaching nineteen flags from one output therefore requires at least eighteen further ORs false at that row.

The Lean theorem contains the full signed bank and row lists as literals. In addition to the criterion for arbitrary z, it proves unconditional exclusion when either input to the third OR is guard-masked and its partner is any bank wire. Each of the 45 masked wires has a pivot where it is true or has empty flag support. In the latter case the partner alone supplies the flags. Such a pivot is available before choosing the partner.

The independent replay checks all bank words against the case-35 wire evaluator. It examines 4,140 unordered-source/mask encodings (equal inputs allowed). Of 2,585 distinct truth columns, 2,433 satisfy the criterion directly. This covers 883 of 1,035 raw/raw layouts and every one of the 3,105 layouts with at least one mask. Across these exclusions the remaining gates may appear in any order. There are 152 raw/raw third choices outside this argument. The file case35-h19-third-or-packing-residual-154.json lists their zero-based (wire, wire, mask) representatives. An exact independent-set computation finds that only negative rows 46 and 198 initially have width nineteen. Adding any of the 152 residual columns reduces both widths to eighteen. Another choice of flags at one negative row cannot extend this particular criterion. With an OR budget of seventeen, a separating tail for one of these residual columns must therefore spend all seventeen ORs false on each of rows 46 and 198. This supplies two necessary gate-value constraints for a future exact search.

## Previous frontier and independent SAT run

Checkpoint 153 selected (16,44,1), giving z = (wire 16 AND wire 32) OR wire 44. Its more restricted sixth-ordinary-operation census fixes positions four and five to OR and six to AND. The authenticated input had 234 independent and 66 dependent products, 264 distinct and 130 maximal. Four workers had a shared wall cap of 900 seconds over grouped discovery, verification, weighted fallback and verification. Each weighted MILP had a twelve-second limit and a single thread. Seventy grouped records left four distinct products, two maximal. Two weighted records closed those. A separate audit verified 3,240 source routes and all 264 product floors. The signed-supply floors are 20 ORs on 225 products and 21 ORs on 39, against a budget of 19.

The independent CaDiCaL run used the physical history through AND(16,32), OR(44,45), a 180-second budget, all 52 positives, four specified negative seeds and the encoder's other rows. The actual result was UNKNOWN on 59 encoded rows with zero decoded candidates. For raw OR(18,42) after the exact physical nineteen-gate prefix, a separate 120-second CaDiCaL run tried 43 more gates with at most seventeen ORs. Before encoding, it recomputed and checked both width-eighteen packings on the physical wires. The CNF forces every following OR false on rows 46 and 198, as both pivots need all seventeen false ORs. This run leaves the remaining AND inputs and guard-read count unrestricted. Its first row set is all 52 positives and seven negatives. This run also returned UNKNOWN with zero decoded candidates. The unrestricted 63-gate question remains open.

## Checks

Pinned Lean 4.36.0 and repository checker in check mode, with dependency sources verified against the upstream commit above.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35ThirdOrPacking; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2184 constants
manifest {'rests_on': 1, 'defs': 94}
third ORs directly excluded / remaining / gains 2433 152 [2267, 92, 20, 19, 18, 17]
max packing at each pivot before third OR [(13, 18), (14, 74), (15, 111), (16, 150), (17, 99), (18, 14), (19, 2)]
residual maximum widths at negative rows 46 and 198 [((18, 18), 152)]
residual representative layouts 152 sha256 b2643d6dadf37f2f7a06b793999bb904889157dad481e803de52c662d535e8f8
banks / source routes 72 3240
(hops, final guard bit) / routes [((0, False), 2880), ((1, False), 216), ((1, True), 144)]
best supplied floors (0 = unresolved) [(20, 225), (21, 39)]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(16,32) then OR(44,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
OR operands / seconds / verdict / encoded rows / decoded candidates 18 42 120 UNKNOWN 59 0
```

## Replay and next case

The cumulative census below applies the historical sixth-AND cuts and the new third-OR packing rule. Its survivor count is for this narrower gate order. Keep the new --prefix-packings argument and the existing --pivot argument on subsequent replays.

```text
fresh (16, 43, 0) 2652 332713 0 0 0
fresh (16, 43, 1) 2651 332287 0 0 0
fresh (16, 44, 1) 2720 343680 0 0 0
pivot column / products / layouts / row / further OR floor (16, 44, 0) 1 1 198 18
ranks / sha256 12995 4b0cdf5e3c88ee6e850eb56dbdd540a8da276b46d2f70d9671517cc3a0e8a768
covered / residual / maximal 2467 118 112
mask / distinct / distinct missing / layouts missing 0 969 118 118
mask / distinct / distinct missing / layouts missing 1 897 0 0
mask / distinct / distinct missing / layouts missing 2 669 0 0
mask / distinct / distinct missing / layouts missing 3 531 0 0
double-masked maximal representatives 0
next / down-set (18, 42, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2652 332741 11 233 11 233 139 2bc275cff8e66698180061b856e0c651bb28b861573076da69a6f50e986d747e
survivors with marginal but no common-pool coverage 0
```

Run from the fork repository root. The first block regenerates the witness ledgers and the second runs the cumulative census. Both verify the uncompressed SHA-256 of the preceding checkpoint.

```bash
timeout 900 bash -s <<'LEDGERS'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-16-44-mask1-postmask-frontier-153.json.gz
h=cccc5a6e495e77b410cdcf88a43c3d462ef820ac43300321a4ecfb34812cd107
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-16-44-mask1
python -u "$p" discover "$f" "$h" "$s-grouped-154.jsonl.gz" --pair 16 44 --mask 1 >/tmp/disc154
python -u "$p" verify "$f" "$h" "$s-grouped-154.jsonl.gz" --pair 16 44 --mask 1 --output /tmp/left154.gz >/tmp/ver154
h=$(gzip -dc /tmp/left154.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left154.gz "$h" "$s-weighted-154.jsonl.gz" --pair 16 44 --mask 1 >/tmp/wgt154
python -u "$p" verify /tmp/left154.gz "$h" "$s-weighted-154.jsonl.gz" --pair 16 44 --mask 1 --output /tmp/last154.gz >/tmp/end154
LEDGERS
set -eu
r=research/results
s=$r/case35-h19-16-44-mask1
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-153.json.gz" "25b923a5b297e8a23014b41689de39572928f6f57cd7b1d34bd2f7915a4caf4e" 154 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --case 16 43 1 --case 16 44 1 --prefix-packings lean/PEqualNP/Research/PlaneCase35ThirdOrPacking.lean --pivot "$r/case35-h19-16-44-mask0-pivot-153.json" --skip-empty --ledger "$s-grouped-154.jsonl.gz" --ledger "$s-weighted-154.jsonl.gz" >/tmp/pivotall154
python research/order3_case35_pruning_audit.py research/results/case35-h19-16-44-mask1-postmask-frontier-153.json.gz cccc5a6e495e77b410cdcf88a43c3d462ef820ac43300321a4ecfb34812cd107 research/results/case35-h19-16-44-mask1-{grouped,weighted}-154.jsonl.gz
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35ThirdOrPacking.lean research/statements/PlaneCase35ThirdOrPacking.txt check
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 16 32 --after-fifteen OR 44 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit154.txt --solver "$CADICAL"
OPENBLAS_NUM_THREADS=1 python research/order3_case35_tight_pivot_search.py 18 42 --seconds 120 --solver "$CADICAL" --witness /tmp/raw1842-witness154.txt
OPENBLAS_NUM_THREADS=1 PYTHONPATH=research python - <<'WIDTHS'
from collections import Counter
from pathlib import Path
from hashlib import sha256
from order3_case35_extend_masked_frontier import third_or_packings
from order3_case35_h19_masked_point_pairs import prefix_sources
from order3_case35_h19_zero_twelve_certificates import POS, packing
from order3_case35_third_column_cover import witnesses
import json
s = prefix_sources()
columns = witnesses(s)
closed = third_or_packings(Path("lean/PEqualNP/Research/PlaneCase35ThirdOrPacking.lean"), s, columns)
def width(bank, j):
    edges = {w & POS for w in bank if not (w >> (52+j)) & 1 and (w & POS).bit_count() > 1}
    return len(packing(tuple(sorted(edges))))
widths = [width(s, j) for j in range(468)]
hard = [j for j,v in enumerate(widths) if v >= 19]
assert hard == [46,198] and max(widths)==19
residual = sorted(set(columns) - closed, key=columns.get)
counts = Counter(tuple(width([*s, w], j) for j in hard) for w in residual)
assert all(max(pair)<19 for pair in counts)
print("max packing at each pivot before third OR",sorted(Counter(widths).items()))
print("residual maximum widths at negative rows 46 and 198", sorted(counts.items()))
enc = json.dumps([list(columns[w]) for w in residual],separators=(",",":")).encode()
assert all(columns[w][2]==0 for w in residual)
print("residual representative layouts",len(residual),"sha256",sha256(enc).hexdigest())
out=Path("research/results/case35-h19-third-or-packing-residual-154.json")
out.write_bytes(enc)
WIDTHS
```
