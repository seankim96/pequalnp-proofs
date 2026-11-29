# Case 35, OR(0, AND(19,32)) and shared guarded preloads

L-meta-2625, checkpoint 80, parent e32e81d95ee784f59fd634a3c48adf91491151d1. At 2026-11-29T16:27:24.753Z the project map listed this unit as a conjecture. The targeted desk returned gap null (not open). No lease was acquired, renewed or released. Of the four authored upstream PRs, #7762 and #8170 were already merged and had no actionable review. Reviewed 108 fork refs before choosing this work.

## Ordered branch

Fix case 35 and the prefix in the SAT command below. The third OR column in the ordered search is wire 0 OR (wire 19 AND guard wire 32). Use exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 suffix ORs. On 52 positive and 468 negative boundary rows, the parent frontier for the sixth ordinary AND had 118 independent products and 15 dependent products, with 120 distinct and 67 maximal. Group discovery used four workers, initial width four, greedy integer witnesses and recursive bisection. Seventeen certificates give a floor of 20 suffix ORs and four give 21. The weighted fallback received zero products. Exact integer replay covered every product, excluding this ordered branch.

```text
floor histogram [(20, 17), (21, 4)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
floor histogram []
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
```

A second search grouped all 67 maximal products initially and bisected groups when a checked integer witness was unavailable. Up to four workers ran single-threaded HiGHS with a 12-second limit per objective. The optimizer status histogram was {0: 72, 2: 65} (0 optimal, 1 budget limit or interruption, 2 infeasible for that auxiliary objective). Only integer witnesses that passed replay were used. A failed grouping does not exclude a circuit. The minimum-cover audit enumerated the eligible certificates for each product and solved the resulting finite hitting-set problem exactly. Its minimum refers only to the named ledgers. An independent HiGHS set-cover replay (60-second limit, zero relative gap) also returned optimal, with objective and dual bound both 14. The successor archive uses the baseline ledger so previously published ranks can be extended independently of solver heuristics.

```text
checked pools, covered 20 120
Baseline:
products / available certificates / minimum 120 21 18
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
Baseline followed by wide ledger:
products / available certificates / minimum 120 41 14
one-based lines across the supplied ledgers [1, 4, 5, 9, 10, 11, 12, 13, 16, 17, 18, 20, 22, 32]
```

## Direct physical SAT

The physical prefix ends with AND(19,32) and OR(0,45). This SAT search allows at least 19 guard reads and enables operator and shared-guard bounds. The 90-second CaDiCaL budget expired with 59 rows encoded and zero decoded candidates. Its verdict is UNKNOWN. The unrestricted 63-gate lower bound remains open.

```text
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then AND(19,32) then OR(0,45) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
```

## Lean theorem

Given any family of target columns, one donor can simultaneously cover each target either raw or ANDed with the guard exactly when it covers one combined signed column. The choice is fixed per target across all rows. On positive rows the combined column is the union. On negative rows each target must either accept the row or be maskable with the guard off. Maskability means the guard is on at every positive row required by that target. The theorem certifies the envelope criterion used in group discovery. The integer replay above checks the actual branch and the solver result has its own scope.

```text
ACCEPTED (check): PEqualNP.Research.PlaneGuardedPreloadEnvelope; axioms [Classical.choice, propext, Quot.sound]; kernel re-checked 1715 constants
```

Official checker in check mode, pinned Lean 4.36.0, upstream checkout b09b0ab7f19aec9af45af7fd4f2ab877b6fb1906. Source and import guards and manifest digests checked. [One-file commit](https://github.com/seankim96/pequalnp-proofs/commit/203e9bf92dd636765374eb08d8363b21b2538f43) · [Upstream comparison](https://github.com/open-goat/pequalnp-proofs/compare/main...seankim96:pequalnp-proofs:research/l-meta-2625-guarded-preload-envelope).

## Successor and replay

```text
case35-h19-0-19-mask2-grouped-80.jsonl.gz [(20, 17), (21, 4)]
case35-h19-0-19-mask2-weighted-80.jsonl.gz []
common independent pairs 3342405
source layouts / unique columns 4140 2585
fresh (19, 36, 1) 2646 331099 0 0 0
fresh (14, 19, 3) 2649 329697 0 0 0
fresh (16, 19, 3) 2649 329697 0 0 0
fresh (18, 19, 3) 2649 329697 0 0 0
fresh (19, 23, 3) 2649 329700 0 0 0
fresh (19, 42, 1) 2647 331358 0 0 0
fresh (19, 43, 1) 2646 331154 0 0 0
fresh (19, 44, 1) 2710 341629 0 0 0
fresh (36, 42, 0) 2648 331993 0 0 0
fresh (36, 43, 0) 2647 331849 0 0 0
fresh (36, 44, 0) 2648 331902 0 0 0
fresh (42, 43, 0) 2649 332204 0 0 0
fresh (43, 44, 0) 2650 332232 0 0 0
fresh (0, 19, 2) 2704 340472 0 0 0
ranks / sha256 9702 bbe36c3bb007822cccb3bf078e1bb4a8e97fe742e8dee80620b4ad17ab0c2d60
covered / residual / maximal 1493 1092 898
mask / distinct / distinct missing / layouts missing 0 969 824 827
mask / distinct / distinct missing / layouts missing 1 897 231 251
mask / distinct / distinct missing / layouts missing 2 669 238 277
mask / distinct / distinct missing / layouts missing 3 531 33 52
double-masked maximal representatives 25
next / down-set (1, 19, 2) 3
OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256 2703 340336 167 176 55 202 101 bdf754c9438d1a37a18cd99db048b4ac1c017b2ce2cfd277475f15cb3c7cdecd
survivors with marginal but no common-pool coverage 0
```

Use the research checkout and set CADICAL to the pinned toolchain's cadical executable. Archive SHA-256 values are of the decompressed payloads.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 0 45 --all-positives --negative-seed 1 --negative-seed 2 --negative-seed 39 --negative-seed 317 --negative-seed 434 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 90 --solver "$CADICAL"
set -eu
cd /path/to/research-checkout
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-0-19-mask2-postmask-frontier-79.json.gz
h=34f52885f32255555deeed1a61fe0f6b079aa5f1521d030e39f998933cfa3cc4
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-0-19-mask2
python -u "$p" discover "$f" "$h" "$s-grouped-80.jsonl.gz" --pair 0 19 --mask 2 >/tmp/disc80
python -u "$p" verify "$f" "$h" "$s-grouped-80.jsonl.gz" --pair 0 19 --mask 2 --output /tmp/left80.gz >/tmp/ver80
h=$(gzip -dc /tmp/left80.gz|sha256sum|cut -d' ' -f1)
python -u "$p" weighted /tmp/left80.gz "$h" "$s-weighted-80.jsonl.gz" --pair 0 19 --mask 2 >/tmp/wgt80
python -u "$p" verify /tmp/left80.gz "$h" "$s-weighted-80.jsonl.gz" --pair 0 19 --mask 2 --output /tmp/last80.gz >/tmp/end80
if grep -q 'union, maximal 0 0 0 0' /tmp/end80; then
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-79.json.gz" 999c33014bb16b0e41c51de9b1a5318d508705b5d9d1bc80dfb71f7bd3a51124 80 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --ledger "$s-grouped-80.jsonl.gz" --ledger "$s-weighted-80.jsonl.gz" >/tmp/all80
fi
python research/order3_case35_masked_certificate_cover.py "$f" 34f52885f32255555deeed1a61fe0f6b079aa5f1521d030e39f998933cfa3cc4 "$s-grouped-80.jsonl.gz" "$s-wide-80.jsonl.gz" --case 0 19 2
```

The optional wide-ledger discovery used this driver with PYTHONPATH=research from the research checkout. Minimum-cover replay above uses the committed witnesses directly.

```python
from order3_case35_grouped_prefix_frontier import frontier, groups, try_group, verify
from order3_case35_h19_guard_envelopes import least_preload
from order3_case35_h19_weighted_floor import discover_weighted
from order3_case35_h19_zero_twelve_certificates import BASE,maximal
from order3_case35_h19_masked_point_pairs import supply_test
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import json,gzip
r=Path('research/results')
left,right=frontier(r/'case35-h19-0-19-mask2-postmask-frontier-79.json.gz','34f52885f32255555deeed1a61fe0f6b079aa5f1521d030e39f998933cfa3cc4')
def work(batch):
    witness,_=try_group(batch)
    statuses=[]
    if not witness:
        witness,statuses=discover_weighted(least_preload(batch,BASE[32]))
    return witness,statuses
if __name__=='__main__':
    batches=list(groups(left|right,67))
    assert len(batches)==1
    found=[]
    # Retain one group when its verified floor suffices, otherwise bisect.
    with ProcessPoolExecutor(max_workers=4) as pool:
        while batches:
            next_round=[]
            for batch,(w,st) in zip(batches,pool.map(work,batches)):
                print(len(batch),st,'floor',w[-1] if w else None,flush=True)
                if w:
                    rank=verify(w)
                    assert all(supply_test([rank],19,0,2)(p) for p in batch)
                    found.append(w)
                else:
                    assert len(batch)>1
                    mid=len(batch)//2
                    next_round.extend([batch[:mid],batch[mid:]])
            batches=next_round
    ranks=list(map(verify,found))
    check=supply_test(ranks,19,0,2)
    assert all(check(p) for p in left|right)
    dst=r/'case35-h19-0-19-mask2-wide-80.jsonl.gz'
    dst.write_bytes(gzip.compress(('\n'.join(map(json.dumps,found))+'\n').encode(),mtime=0))
    print('checked pools, covered',len(found),len(left|right),flush=True)
```

To replay the kernel judgement, copy the module and expected statement into the pinned checkout and run `node tools/check-lean.mjs lean/PEqualNP/Research/PlaneGuardedPreloadEnvelope.lean research/statements/PlaneGuardedPreloadEnvelope.txt check`.
