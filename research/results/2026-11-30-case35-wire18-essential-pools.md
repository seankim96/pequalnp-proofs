# L-meta-2625 · checkpoint 95 · wire 18 and the irredundant pool cover

Continues fork commit 0c043ceea7581ced24cac2d6ebf3d8577e5a44b7. On November 30 the public export returned ('2026-11-30T07:18:17.720Z', [2625, 'j', [], '20e5c8a55a15', 1795511182, 0, -1]); the desk marked this unit not_open / set_aside. No lease was taken, renewed or released. Reviewed the 128 fork heads and four authored upstream PRs. PRs 7762 and 8170 remain merged with acceptance comments and no requested changes. The current join instructions allow an unleased proof of a desk statement; these narrower results are kept on the fork. The unrestricted 63-gate question remains conjectural.

## Restricted exclusion

Case 35, third OR equal to wire 18 OR (wire 19 AND guard 32); exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 suffix ORs. The parent frontier has 158 distinct sixth ordinary AND products and 83 maximal representatives over 52 positive and 468 negative inputs. A four-worker search in groups of four, bisecting unsuccessful groups, found 37 packing certificates. Two candidates remained, with one maximal representative. Weighted clique search used a 12-second limit for each MILP objective; the final packing replays with an integer OR floor of 20. All 158 products are excluded under the stated restrictions.

## Why all 38 certificates matter

Each certificate supplies two preload columns. A donor is one of these columns or its conjunction with the guard. A pool must supply both the anchor (wire 3 AND wire 15) and the requested product, allowing different donors from that same pool. A supply is valid when it preserves all required positive bits and introduces no additional negative bit. The Lean theorem checks the 158 literal targets, the ordered 38 pairs of columns, the anchor, and the guard. Every target is served; for every pool there is a target that only that pool serves. In ascending target order the weighted pool is uniquely needed at indices 6 and 19. Exactly 115 products are served by one pool, 40 by two and three by three. Thus every covering subfamily of this ledger has size 38. This is an exact lower bound on the number of pools in this particular cover. Stronger certificates outside this ledger could cover more. The Python replay separately authenticates the frontier and proves the numerical OR floors for the recorded pools.

## Row-suite minimum and change across branches

The 158 targets, 46 donor wires and two guard states give 14,536 comparisons, reducing to 8,691 distinct mismatch masks and 70 inclusion-minimal constraints. The second Lean theorem gives an explicit 46-row cover and checks every cover has at least 46 rows: 42 are mandatory, and the remaining obligations require at least four. HiGHS returned objective and dual bound 46 within its 60-second budget. Independent incidence-profile and inclusion-exclusion counts give 6,872 optimal suites, each with 44 positive and two negative rows.

Across 16 frontiers there are 301,116 physical comparisons. Exactly one new minimal requirement appears; it is supplied only by sorted target 30 and raw donor 26 in wire 18. Of 48 earlier 55-row optima, 32 survive. The 16 rejected suites extend the 49 fixed rows by 223, 488, and one member from each of (25,27), (198,200), (295,496), (412,414). Every rejected suite has exactly two single-row repairs: replace its selected row from (25,27) with 24, or replace its selected row from (412,414) with 402. The 32 repair edges lead to 16 distinct surviving suites, each reached twice. This classification is exact enumeration. A separate CaDiCaL check with 120 seconds per run recovered the last unblocked optimum and returned UNSAT after blocking all 32. This SAT problem concerns row selection.

A separate 180-second physical 63-gate CaDiCaL run used all positive rows, five seeded negatives, the fixed prefix, operator counts, shared guard and at least 19 guard reads. Verdict UNKNOWN, no decoded witness.

## Checked files and resumption

One-file proof branches on upstream d333012e3ba85811c9446a4965c966d1b24f2354:
- d7c3813bffa6ca9ce61576def8501bf5b6ba34a3 (pool cover and its private targets).
- c1b5380ee390e042f845b5d8d1613faeb93c1080 (minimum row suite).

Both use the pinned Lean 4.36.0 official checker. Checked the source SHA-256 entries of the manifests and correspondence with the published files.

```text
ACCEPTED (check): PEqualNP.Research.PlaneCase35WireEighteenIrredundantPools; axioms [propext]; kernel re-checked 1717 constants
ACCEPTED (check): PEqualNP.Research.PlaneCase35MaskEighteenProfileMinimum; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1730 constants
ranks / sha256 10344 77cfe561c07800e84103c9c4f3a4d33b10691870b2dcf8d6873eaf17a9bf9516
covered / residual / maximal 1541 1044 882
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 230 250
mask / distinct / distinct missing / layouts missing 2 669 191 230
mask / distinct / distinct missing / layouts missing 3 531 24 40
double-masked maximal representatives 22
next / down-set (19, 20, 1) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2707 341070 15 97 11 99 45 0175df02edbec119fdf54c61e5b76f6b3d56a42e59a2a284e7d48c9454f07945
survivors with marginal but no common-pool coverage 0
```

## Replay

From the research checkout, set CADICAL to the pinned toolchain's cadical.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 18 45 --all-positives --negative-seed 8 --negative-seed 102 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"
set -eu
cd /path/to/research-checkout
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-18-19-mask2-postmask-frontier-94.json.gz
h=447c9cf2509e6f6cda7b1bf246bdd52dcb7c24c5afc0a72b8ad349082abf535c
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-18-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-95.jsonl.gz" --pair 18 19 --mask 2 >/tmp/disc95
python -u "$p" verify "$f" "$h" "$s-grouped-95.jsonl.gz" --pair 18 19 --mask 2 --output /tmp/left95.gz >/tmp/ver95
h=$(gzip -dc /tmp/left95.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left95.gz "$h" "$s-weighted-95.jsonl.gz" --pair 18 19 --mask 2 >/tmp/wgt95
python -u "$p" verify /tmp/left95.gz "$h" "$s-weighted-95.jsonl.gz" --pair 18 19 --mask 2 --output /tmp/last95.gz >/tmp/end95
if grep -q 'union, maximal 0 0 0 0' /tmp/end95; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-94.json.gz" 996df559e7aaac7119aa460d68ae98bd52962cdf175e0efa0da33a1f3d5cc177 95 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --skip-empty --ledger "$s-grouped-95.jsonl.gz" --ledger "$s-weighted-95.jsonl.gz" >/tmp/all95
fi
python research/order3_case35_wire18_pool_literals.py
python research/order3_case35_mask_three_profile_minimum.py --wire 18
python research/order3_case35_wire18_repairs.py --solver "$CADICAL"
```

For each new Lean module and its accompanying expected statement, use `node tools/check-lean.mjs lean/PEqualNP/Research/NAME.lean research/statements/NAME.txt check` in the pinned checkout.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(18,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
group size, passed: [((3, False), 1), ((4, False), 11), ((4, True), 9)]
group size, passed: [((1, True), 1), ((2, False), 5), ((2, True), 18)]
group size, passed: [((1, False), 1), ((1, True), 9)]
floor histogram [(20, 24), (21, 13)]
independent, dependent, union, maximal 2 0 2 1 3fb615ff56db6b756b48735e4a93e608fdd574d04e3875072e8eac22e54d005d
0x110300440400038140003400040c0002c0160002100002801c0001a000000000d8400005a20000000688000000003500010 MILP statuses [(129, -8, 0), (129, 0, 0), (129, 4, 0), (97, -14, 0)] floor 20
floor histogram [(20, 1)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / necessary pools / minimum replayed OR floor 158 38 20
products served by just one pool 115
targets / wires / comparisons / distinct / minimal 158 46 14536 8691 70
minimum and selected row indices 46 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 71, 100]
forced positives / minimum for pure positive and pure negative clauses 42 44 0
positives / negatives / extendible positive sets / suites 44 2 4 6872
positives / negatives / extendible positive sets / suites 45 1 0 0
positives / negatives / extendible positive sets / suites 46 0 0 0
comparisons / distinct / previous and new minimal masks 301116 162095 112 113
additional mask / positive and negative rows / suppliers (target, donor, guarded) 0x6f5851fa8bac0d000e80000009ab85b5c0c3e358001d00000000000000000003c7ee2e2fc08d27de83f001481d0014601514001040000001000000 1 129 [(30, 26, 0)]
forced / additional / exact joint minimum 49 6 55
positives / negatives / joint suites 49 6 0
positives / negatives / joint suites 50 5 32
positives / negatives / joint suites 51 4 0
positives / negatives / joint suites 52 3 0
positives / negatives / joint suites 53 2 0
positives / negatives / joint suites 54 1 0
positives / negatives / joint suites 55 0 0
all but last blocked SAT, expected suite recovered
all blocked UNSAT
lost / survivors / distinct single-swap destinations / incoming-degree histogram 16 32 16 [(2, 16)]
```
