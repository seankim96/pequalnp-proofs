# Checkpoint 127 · L-meta-2625 · OR(13,36), mask 0

Resumed from fac2b1ec035c6ebfc3e14af351fb9bd80f3197f3. The project export at 2026-12-01T15:22:56.062Z still lists L-meta-2625 as a conjecture. Inspected 172 fork heads and existing PRs. There are no open PRs by seankim96. #7762 and #8170 were merged with ACCEPTED feedback and no outstanding review. This independently selected research subcase has no desk lease. No lease was taken or changed. The one-file branch at 52333bb595672b7a84e57b587231a4bd7d32a3b9 is for inspection. The posted unit has a different statement.

## Branch and budgets

Use the inherited case-35 normal form, exactly 19 AND gates reading wire 32, ten ordinary AND gates and at most 19 suffix OR gates. The third OR is fixed at (13,36), with both inputs unmasked. The parent frontier for the sixth ordinary AND contains 208 independent products and 26 dependent products, ten shared, giving 224 distinct truth columns and 113 maximal representatives. The first stage grouped up to four maximal products, bisected failed groups and used four workers, with a combined 600-second wall limit for discovery and replay. All 224 products were covered by 43 verified integer certificates. No weighted fallback was required. The independent targeted strengthening stage sought floor 21 with seed zero and another 600-second wall limit.

The separate CaDiCaL search relaxed the number of guard reads to at least 19 with a 180-second solver budget. It returned UNKNOWN, 59 encoded rows, zero decoded candidates. Only the fixed exact-count subcase has been excluded. The unrestricted 63-gate question is open.

## Lean statement and checks

For each product in the baseline table, a single certified preload pair supplies the first AND and the product on all 52 positive and 468 negative rows. Either column may be selected directly or after masking with wire 32. The new theorem also quantifies over every binary predicate F that passes from a pair of dominating columns to the dominated pair. If F holds on every ordered pair of reads from the chosen pool, it holds on the first AND and the target product together. This lets later proofs apply a continuation invariant without repeating the individual dominance tests. The kernel proves the signed bit tests and this transfer. Integer certificate replay establishes the OR cost labels. The generator independently decodes the emitted limbs and checks that its products exactly match the parent frontier.

Used pinned Lean 4.36.0 and the official checker against the recorded statement. Local verdict ACCEPTED (check). The checker, toolchain pin, manifest and project definition paths match between checker base 28164b458838a782a295f813b2160036f737cbe7 and observed upstream 2fa45ce1eebafb20e1f64b3dd0aaba6ec0532e7d. The strengthened ledger is included in the final rank archive and successor census. Its additional bounds were replayed separately from the baseline Lean table.

```text
group size, passed: [((1, True), 1), ((4, False), 11), ((4, True), 17)]
group size, passed: [((2, False), 3), ((2, True), 19)]
group size, passed: [((1, True), 6)]
floor histogram [(20, 26), (21, 17)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
independent / dependent / distinct 208 26 224
source records / selected records / product floors 43 41 [(20, 158), (21, 66)]
PlaneCase35Thirteen36SignedCover 95 verified source hashes
initial products / groups 158 21
group outcomes / uncovered [((2, False), 1), ((4, False), 20)] 158
group outcomes / uncovered [((1, True), 2), ((2, False), 20), ((2, True), 20)] 69
group outcomes / uncovered [((1, False), 7), ((1, True), 31)] 17
baseline / total / product floor transitions 43 96 [((20, 20), 17), ((20, 21), 141), ((21, 21), 66)]
strongest per product minimum witnesses 75 [3, 5, 9, 11, 13, 16, 18, 20, 23, 25, 28, 30, 31, 32, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96]
floor 20 minimum witnesses 37 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 42, 43]
case35-h19-13-36-mask0-grouped-127.jsonl.gz [(20, 26), (21, 17)]
case35-h19-13-36-mask0-weighted-127.jsonl.gz []
case35-h19-13-36-mask0-target21-seed0-127.jsonl.gz [(21, 53)]
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (13, 36, 0) 2648 331891 0 0 0
ranks / sha256 11504 f9aca222fa629d9cdeb4802b693644d60d9e74983a1c351d68fd6395c8ba6aeb
covered / residual / maximal 1621 964 849
mask / distinct / distinct missing / layouts missing 0 969 786 789
mask / distinct / distinct missing / layouts missing 1 897 208 228
mask / distinct / distinct missing / layouts missing 2 669 163 202
mask / distinct / distinct missing / layouts missing 3 531 21 34
double-masked maximal representatives 21
next / down-set (13, 42, 0) 2
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2650 332250 243 277 32 309 88 30c6e2f84c95b34c43e22423fc3749a670cbf7d02e0ddbc7bea943962187ae80
survivors with marginal but no common-pool coverage 0
```

## Reproduction

The complete census command below rechecks the historical cases. The session used the equivalent incremental path after authenticating the parent rank digest, its 1619/966/850 counts and successor.

```bash
timeout 600 bash <<'GROUPED'
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-13-36-mask0-postmask-frontier-126.json.gz
h=410c52d6e3cf3ecf8cb7cee505fecbfb069fb9ae6d27f28ac6d0baa5b1f84ed3
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-13-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-127.jsonl.gz" --pair 13 36 --mask 0 >/tmp/disc127
python -u "$p" verify "$f" "$h" "$s-grouped-127.jsonl.gz" --pair 13 36 --mask 0 --output /tmp/left127.gz >/tmp/ver127
h=$(gzip -dc /tmp/left127.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left127.gz "$h" "$s-weighted-127.jsonl.gz" --pair 13 36 --mask 0 >/tmp/wgt127
python -u "$p" verify /tmp/left127.gz "$h" "$s-weighted-127.jsonl.gz" --pair 13 36 --mask 0 --output /tmp/last127.gz >/tmp/end127
GROUPED
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
s=research/results/case35-h19-13-36-mask0
f=$s-postmask-frontier-126.json.gz
h=410c52d6e3cf3ecf8cb7cee505fecbfb069fb9ae6d27f28ac6d0baa5b1f84ed3
prior=("$s-grouped-127.jsonl.gz" "$s-weighted-127.jsonl.gz")
for seed in 0; do
  out="$s-target21-seed$seed-127.jsonl.gz"
  timeout 600 python -u research/order3_case35_targeted_frontier.py "$f" "$h" "$out" "${prior[@]}" --case 13 36 0 --target 21 --seed "$seed" >/tmp/target127-"$seed"
  prior+=("$out")
done
python research/order3_case35_signed_witness_table.py --checkpoint 127
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Thirteen36SignedCover.lean research/statements/PlaneCase35Thirteen36SignedCover.txt check
set -eu
r=research/results
s=$r/case35-h19-13-36-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-126.json.gz" "55a025225041631efd92fe883ae3cc5028848fe3f60a5b462fcd57346a15b076" 127 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --case 10 36 0 --case 10 43 0 --case 11 36 0 --case 11 43 0 --case 13 36 0 --skip-empty --ledger "$s-grouped-127.jsonl.gz" --ledger "$s-weighted-127.jsonl.gz" --ledger "$s-target21-seed0-127.jsonl.gz" >/tmp/all127plus
CADICAL=$(command -v cadical)
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 13 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit127.txt --solver "$CADICAL"
```

Standalone cover audit (run from repository root with PYTHONPATH=research)

```python
from collections import Counter
from pathlib import Path
import gzip,json
from order3_case35_h19_zero_twelve_certificates import BASE,POS
from order3_case35_masked_certificate_cover import minimum_cover
from order3_case35_grouped_prefix_frontier import frontier,verify
s='research/results/case35-h19-13-36-mask0-'
l,r=frontier(Path(s+'postmask-frontier-126.json.gz'),'410c52d6e3cf3ecf8cb7cee505fecbfb069fb9ae6d27f28ac6d0baa5b1f84ed3')
records=[]
def hits(w,t):
    return (t & POS & w) == (t & POS) and (w>>52) == ((w&t)>>52)
for mode in ('grouped','weighted','target21-seed0'):
    for line in gzip.open(s+mode+'-127.jsonl.gz'):
        a,b,k=verify(json.loads(line))
        wires=(a,b,a&BASE[32],b&BASE[32])
        assert any(hits(w,BASE[3]&BASE[15]) for w in wires)
        records.append((k,{p for p in l|r if any(hits(w,p) for w in wires)}))
    if mode=='weighted': baseline=len(records)
hist=Counter()
best=[];threshold=[]
for p in sorted(l|r):
    old=max(k for k,hit in records[:baseline] if p in hit)
    new=max(k for k,hit in records if p in hit)
    hist[old,new]+=1
    best.append(frozenset(i for i,(k,hit) in enumerate(records,1) if k==new and p in hit))
    threshold.append(frozenset(i for i,(k,hit) in enumerate(records,1) if k>=20 and p in hit))
print('baseline / total / product floor transitions',baseline,len(records),sorted(hist.items()))
for label,clauses in [('strongest per product',best),('floor 20',threshold)]:
    selected=minimum_cover(clauses)
    assert all(c.intersection(selected) for c in clauses)
    print(label,'minimum witnesses',len(selected),selected)
```

Uncompressed SHA-256

```text
04d1ae707c5ee44a70a3e6c74ce74490bf97f98fb0e9c6e47649dba31614d873  case35-h19-13-36-mask0-grouped-127.jsonl.gz
3beb1b07f7dcce94a22daf82738b2a5911b742bb8fa223ba7ea9bd879b0cd661  case35-h19-13-36-mask0-target21-seed0-127.jsonl.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-13-36-mask0-weighted-127.jsonl.gz
30c6e2f84c95b34c43e22423fc3749a670cbf7d02e0ddbc7bea943962187ae80  case35-h19-13-42-mask0-postmask-frontier-127.json.gz
f9aca222fa629d9cdeb4802b693644d60d9e74983a1c351d68fd6395c8ba6aeb  case35-h19-postmask-ranks-127.json.gz
```
