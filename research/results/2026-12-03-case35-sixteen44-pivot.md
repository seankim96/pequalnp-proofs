# Checkpoint 153 · L-meta-2625 · unmasked OR(16,44)

Parent 6880c7b59108a3db4d22b80ac0615f36e80efb40. The [project map](https://data.pequalnp.com/data/map/overview.8cc9ba56afc8.json) generated 2026-12-02T18:21:45.466Z marks the target conjectural. The desk set it aside with three live reductions and no open PR for the unit. No lease taken. Checked 198 fork heads, found no open upstream PR from seankim96, and confirmed #7762 and #8170 are merged with accepted verdicts.

## Branch and budgets

Fix the 17 physical gates of case 35 and 63 gates total. Require exactly 19 guard-reading ANDs overall and the suffix split of ten ordinary ANDs and nineteen ORs. In the sequence omitting guard reads, fix the first six suffix operations to AND(3,15), OR(12,42), OR(16,44), two variable ORs, then an ordinary AND. Allow guarded operands and both independent and dependent variable ORs. The signed test has 52 positive and 468 negative rows.

Checkpoint 152's authenticated frontier comprised 348 independent and 117 dependent products, 431 distinct, 221 maximal. Group discovery and replay plus weighted fallback shared a 900-second wall cap, four workers, and a 12-second cap per weighted MILP. The 120 grouped records left six products. Two weighted records left four. A second run on all four individual products used a 240-second wall cap and the same per-MILP cap. Three further certificates left one independent product. Across the 125 records a separate signed-supply audit gives lower bounds of 20 suffix ORs on 359 products and 21 on 71 products. Their budget is 19.

## Last product: a pivot after paying for both independent ORs

The remaining product has one unordered pair of OR truth columns. Exhaustive enumeration of the raw and guard-masked input encodings gives OR(3,44) and OR(20,45), in either order. Neither output is available as an older wire or its guard mask. Both gates must therefore be paid for, and the preceding two fixed ORs were already paid. After AND(46,47), at most 15 ORs remain. The cumulative census has zero dependent survivors.

At zero-based negative row 198 the 19 zero-based positive flags 1, 4, 8, 15, 16, 17, 18, 19, 20, 24, 28, 30, 31, 34, 37, 41, 43, 44 and 49 form a packing. Every available wire false at this pivot hits at most one of them. Replay includes all 49 prefix wires and their 49 guard masks, allowing guard reads to have occurred anywhere. In particular this includes the raw final product and its mask. The Lean theorem uses these 98 columns projected to the 20 witness rows, with the pivot at bit zero. A separator needs at least 18 subsequent OR gates false at the pivot. To see the bound, follow false support backwards from the output. At an AND one false parent suffices. At a false OR the support splits over its two parents, increasing the number of tracked wires by at most one. Shared parents are counted once. The output needs 19 starting supports, whereas 15 ORs can expose at most 16.

The finite layout enumeration and a byte-for-byte value comparison of all 98 Lean column numerals with the physical projections are replayed below. The proof in PlaneCase35Sixteen44Pivot reuses the support argument from PlaneNegativeOrBudget inside one file. It quantifies over arbitrary suffix lengths, gate choices and output wires on the projected bank. Its one-file fork commit is 568a0b74a3b4dc043b18774aa56ee798bf5bbe6e. This excludes the last layout under the fixed branch constraints.

## Independent nested reads

PlaneNestedBankObstruction proves that the OR of n independently chosen reads from finite nested chains covers an arbitrary family of signed targets iff every selection of one target and n further targets admits joint settings (repetitions allowed). For each donor choose its least restriction sufficient for all negative requirements. A target witnessing failure one level earlier forces any settings serving that target to use at least this much restriction. Test these n blockers together with an arbitrary target to obtain its positive coverage. One-file fork commit f0e5c4e9358a0f0f9dc2ac058440aea4fea9bee5.

Across 125 distinct banks and 432 target columns the numerical audit compares all triples by multiplicity of their nine-mode signatures. The two donors each have three levels: raw, masked by the guard, and masked by both the guard and wire 16. Of 1,667,970,000 bank/triple incidences, 49 fail first at the pair level, zero first at the triple level, and 10,407 are feasible. The remaining incidences already fail at a singleton. A three-row synthetic control exhibits a genuine triple obstruction. These read modes are a separate signed-column calculation and carry no physical gate cost assumption.

## Checks and status

Pinned Lean 4.36.0, repository checker, definitions compared with upstream e921bcb9d62554aae3ad95f6b435a015780d5f8c.

- ACCEPTED (check): PEqualNP.Research.PlaneCase35Sixteen44Pivot; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2180 constants. Verified 95 source hashes.
- ACCEPTED (check): PEqualNP.Research.PlaneNestedBankObstruction; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 2151 constants. Verified 95 source hashes.

The direct 180-second CaDiCaL search on the third-OR prefix returned UNKNOWN. The tighter 120-second physical-prefix search through AND(46,47) also returned UNKNOWN. Both encoded 59 rows and decoded zero candidates. Neither run used the full structural pivot proof as a SAT constraint. The unrestricted 63-gate question is still open.

## Reproduction

Run from the cumulative fork with the pinned Lean toolchain, Python research dependencies, and CaDiCaL. Carry the --pivot argument **along with** previously closed --case arguments in future censuses. Pool ranks by themselves still leave the one independent product.

```bash
timeout 900 bash -s <<'LEDGERS'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-16-44-mask0-postmask-frontier-152.json.gz
h=42c10760b7ea26fa87a3d805b68c80b7437b90a20e618b986ba3d11f8069e087
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-16-44-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-153.jsonl.gz" --pair 16 44 --mask 0 >/tmp/disc153
python -u "$p" verify "$f" "$h" "$s-grouped-153.jsonl.gz" --pair 16 44 --mask 0 --output /tmp/left153.gz >/tmp/ver153
h=$(gzip -dc /tmp/left153.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left153.gz "$h" "$s-weighted-153.jsonl.gz" --pair 16 44 --mask 0 >/tmp/wgt153
python -u "$p" verify /tmp/left153.gz "$h" "$s-weighted-153.jsonl.gz" --pair 16 44 --mask 0 --output /tmp/last153.gz >/tmp/end153

LEDGERS
timeout 240 bash -s <<'INDIVIDUAL'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
s=research/results/case35-h19-16-44-mask0
python -u research/order3_case35_h19_weighted_floor.py /tmp/last153.gz /tmp/individual153.gz >/tmp/retry153
python - <<'PY'
import json,gzip
from pathlib import Path
rows=json.load(gzip.open('/tmp/individual153.gz'))
p=Path('research/results/case35-h19-16-44-mask0-individual-153.jsonl.gz')
p.write_bytes(gzip.compress(''.join(json.dumps(x,separators=(',',':'))+'\n' for x in rows).encode(),mtime=0))
PY
python research/order3_case35_grouped_prefix_frontier.py verify /tmp/last153.gz 3556a154238dc4f8076f42cf35bac9ff06de119bd36295c162b671968e70d7dc "$s-individual-153.jsonl.gz" --pair 16 44 --mask 0 --output /tmp/rest153.gz >/tmp/individualend153
INDIVIDUAL
set -eu
export OPENBLAS_NUM_THREADS=1
r=research/results
f=$r/case35-h19-16-44-mask0-postmask-frontier-152.json.gz
h=42c10760b7ea26fa87a3d805b68c80b7437b90a20e618b986ba3d11f8069e087
ledgers=("$r/case35-h19-16-44-mask0-grouped-153.jsonl.gz" "$r/case35-h19-16-44-mask0-weighted-153.jsonl.gz" "$r/case35-h19-16-44-mask0-individual-153.jsonl.gz")
python research/order3_case35_pruning_audit.py "$f" "$h" "${ledgers[@]}" >/tmp/audit153
python research/order3_two_chain_obstructions.py "$f" "$h" "${ledgers[@]}" >/tmp/triples153

set -eu
r=research/results
s=$r/case35-h19-16-44-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-152.json.gz" "3232500bbb5328dcd1eeaf02de347c738db1496d654e83d63ae42b89515176b6" 153 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --case 16 43 1 --skip-empty --ledger "$s-grouped-153.jsonl.gz" --ledger "$s-weighted-153.jsonl.gz" --ledger "$s-individual-153.jsonl.gz" >/tmp/all153


set -eu
r=research/results
s=$r/case35-h19-16-44-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-152.json.gz" "3232500bbb5328dcd1eeaf02de347c738db1496d654e83d63ae42b89515176b6" 153 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --case 13 42 0 --case 13 43 0 --case 13 44 0 --case 14 36 0 --case 14 36 1 --case 14 42 0 --case 14 42 1 --case 14 43 0 --case 14 43 1 --case 14 44 0 --case 14 44 1 --case 15 36 0 --case 15 36 1 --case 15 42 0 --case 15 42 1 --case 15 43 1 --case 15 44 0 --case 15 44 1 --case 16 36 0 --case 16 36 1 --case 16 42 0 --case 16 42 1 --case 16 43 0 --case 16 43 1 --pivot "$s-pivot-153.json" --skip-empty --ledger "$s-grouped-153.jsonl.gz" --ledger "$s-weighted-153.jsonl.gz" --ledger "$s-individual-153.jsonl.gz" >/tmp/pivotall153


PYTHONPATH=research python - <<'PROJECTION'
import ast
import json
from itertools import combinations_with_replacement
from pathlib import Path
from order3_case35_h19_masked_point_pairs import prefix_sources
from order3_case35_h19_fifth_gate import guard_unions
from order3_case35_first_or import packing
from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_sixth_after_third import third_column, parent_pool

root=Path('research/results')
col=root/'case35-h19-16-44-mask0-postmask-frontier-153.json.gz'
left,dep=frontier(col,'18ce9cc70424920a1e8092289a5b91d98e1b123372aa46174456fc321c515019')
assert len(left)==1 and not dep
p=next(iter(left))
c=json.loads((root/'case35-h19-16-44-mask0-pivot-153.json').read_bytes())
s=prefix_sources()
s.append(third_column(parent_pool(),*c['column']))
forms={}
for i,j in combinations_with_replacement(range(len(s)),2):
    for mask in range(4):
        value=(s[i]&s[32] if mask&1 else s[i]) | (s[j]&s[32] if mask&2 else s[j])
        forms.setdefault(value,[]).append((i,j,mask))
assert forms.keys()==set(guard_unions(s))
matches=[(forms[a],forms[b]) for a,b in combinations_with_replacement([x for x in forms if x&p==p],2) if a&b==p]
assert len(matches)==1 and sorted(matches[0])==[[(3,44,0)],[(20,45,0)]]
s.extend([s[3]|s[44],s[20]|s[45]])
assert s[46]&s[47]==p
s.append(p)
s.extend([w&s[32] for w in s])
pivot,flags=c['packing']
packing(s,(pivot,flags))
rows=[52+pivot,*flags]
words=[sum(((w>>r)&1)<<i for i,r in enumerate(rows)) for w in s]
src=Path('lean/PEqualNP/Research/PlaneCase35Sixteen44Pivot.lean').read_text()
literal=next(l.split(' := ')[1] for l in src.splitlines() if l.startswith('private def words :'))
assert words==ast.literal_eval(literal)
print('OR layouts, projected columns, positive flags, pivot',matches,len(words),len(flags),pivot)
PROJECTION
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Sixteen44Pivot.lean research/statements/PlaneCase35Sixteen44Pivot.txt check
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneNestedBankObstruction.lean research/statements/PlaneNestedBankObstruction.txt check
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 16 44 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit153.txt --solver "$CADICAL"
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 16 44 --after-fifteen OR 3 44 --after-fifteen OR 20 45 --after-fifteen AND 46 47 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 120 --witness /tmp/circuitprecise153.txt --solver "$CADICAL"

```

## Replay output and next frontier

```text
group size, passed: [((1, True), 1), ((4, False), 39), ((4, True), 16)]
group size, passed: [((2, False), 28), ((2, True), 50)]
group size, passed: [((1, False), 3), ((1, True), 53)]
floor histogram [(20, 99), (21, 21)]
independent, dependent, union, maximal 5 1 6 3 cbc5d1fc6b2f9eeddf16d5b6ebe4b5162fc73079d9f4b23b7084d1b1dec5faf6
0x37fe7fedffff383c00000000000003f7ff3c7f9fe7b9efbfe3e1986798a08034089000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0), (97, -10, 0), (97, -8, 0), (97, 0, 0)] floor None
0x440e0000008e09180b4f0cf00809c0000021119303c2dc1e102e080180120000c7c123092427398f840800c38060184610401c1e679868a0000000f000 MILP statuses [(129, -8, 0)] floor 20
0x440e0000008e09180b4f0cf00809c0000021119303c2dc1e102e3ffffffffffffffd23092427398f87fffffffffffffffffffffffffffca0802408f000 MILP statuses [(129, -8, 0)] floor 20
floor histogram [(20, 2)]
independent, dependent, union, maximal 4 0 4 1 3556a154238dc4f8076f42cf35bac9ff06de119bd36295c162b671968e70d7dc
0x37fe7fedffff383c00000000000003f7ff3c7f9fe7b9efbfe3e1986798a08034089000 MILP statuses [(129, -8, 2), (129, 0, 2), (129, 4, 2), (97, -14, 0), (97, -10, 0), (97, -8, 0), (97, 0, 0)] verified OR floor None
0x7f42d640000000000000000000000003a1762785e882ea4004090040000037fe7fedffff383c00000000000003f7ff3c7f9fe7b9efbfe3e1986798a08034089000 MILP statuses [(129, -8, 0)] verified OR floor 20
0x80340000070e0000000001fd004d0ca01a0940000000001fe002d41c000037fe7ffffffffebc00000000000003f7ff3c7f9fe7ffffffe3e1bf77d8a08034089000 MILP statuses [(129, -8, 0)] verified OR floor 20
0xff76fec0070e0000000001fd004d0ca3bb7f6785e882ea5fe40bf6dd000037fe7ffffffffebc00000000000003f7ff3c7f9fe7ffffffe3e1bf77d8a08034089000 MILP statuses [(129, -8, 0)] verified OR floor 21
floor histogram [(20, 2), (21, 1)]
independent, dependent, union, maximal 1 0 1 1 18ce9cc70424920a1e8092289a5b91d98e1b123372aa46174456fc321c515019
banks / source routes 125 5625
(hops, final guard bit) / routes [((0, False), 4993), ((1, False), 382), ((1, True), 250)]
best supplied floors (0 = unresolved) [(0, 1), (20, 359), (21, 71)]
distinct columns / distinct unordered banks 432 125
donor-bank/triple incidences 1667970000
minimal obstruction size 1 / 2 / 3; feasible 1667959544 49 0 10407
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(16,44) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(16,44) then OR(3,44) then OR(20,45) then AND(46,47) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
OR layouts, projected columns, positive flags, pivot [([(3, 44, 0)], [(20, 45, 0)])] 98 19 198
fresh (16, 43, 0) 2652 332713 0 0 0
fresh (16, 43, 1) 2651 332287 0 0 0
pivot column / products / layouts / row / further OR floor (16, 44, 0) 1 1 198 18
ranks / sha256 12923 25b923a5b297e8a23014b41689de39572928f6f57cd7b1d34bd2f7915a4caf4e
covered / residual / maximal 1671 914 824
mask / distinct / distinct missing / layouts missing 0 969 750 753
mask / distinct / distinct missing / layouts missing 1 897 191 207
mask / distinct / distinct missing / layouts missing 2 669 156 193
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (16, 44, 1) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2720 343680 138 234 66 264 130 cccc5a6e495e77b410cdcf88a43c3d462ef820ac43300321a4ecfb34812cd107
survivors with marginal but no common-pool coverage 3
```
