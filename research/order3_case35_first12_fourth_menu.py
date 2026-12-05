"""Replay the fourth-OR operand reduction at ranks (12,82,2704) on the original rows."""
import json
import re
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import and_
from pathlib import Path

from order3_case35_first10_certify import audit_root
from order3_case35_first5_rank61_replay import ALL, children
from order3_case35_first9_rank464_packings import certifies, obligations
from order3_case35_grant1584_packing import transpose
from order3_case35_h19_masked_point_pairs import parent_pool

ROOT = Path(__file__).resolve().parent
PIVOTS = [46, 198]
FLAGS = [[51,47,41,39,34,31,30,27,22,17,16,15,11,18,28,8,4,29],
         [51,47,43,41,39,34,42,30,28,27,20,18,17,40,15,8,5,29]]


def main():
    audit_root(82, 12)
    bank = tuple(parent_pool())
    bank += (bank[30] | bank[37],)
    bank += (bank[0] | bank[12],)
    third = bank[13] | bank[42]
    assert children(bank)[2704] == third
    bank += (third,)
    positives = [transpose(bank, i) for i in range(52)]
    negatives = [transpose(bank, i+52) for i in range(468)]
    packed = [[positives[i] for i in group] for group in FLAGS]
    pivots = [negatives[r] for r in PIVOTS]
    for group, pivot in zip(packed, pivots, strict=True):
        assert len(set(group)) == 18
        assert all((x & y) & ~pivot == 0 for x,y in combinations(group, 2))

    profiles = {}
    for i,x in enumerate(packed[0]):
        for j,y in enumerate(packed[1]):
            common = x & y
            mask = common
            while mask:
                if all(mask & ~n for n in pivots):
                    assert mask not in profiles
                    profiles[mask] = (i,j)
                mask = (mask-1) & common
    masks = sorted(profiles)
    statement = (ROOT/'statements/PlaneCase35FourthOperandMenu.txt').read_text()
    for key, expected in [('positive',positives),('menu',masks)]:
        found = re.search(r'let '+key+r' : List Nat := (\[[^\n]+\])', statement)
        assert found and json.loads(found[1]) == expected
    assert str(pivots)+' : List Nat' in statement and str(packed)+' : List (List Nat)' in statement
    values = {m:reduce(and_, (w for j,w in enumerate(bank) if m >> j & 1), ALL) for m in masks}
    pairs = [(m,n) for m,n in combinations(masks,2)
             if all(x != y for x,y in zip(profiles[m],profiles[n],strict=True))]
    words = {values[m] | values[n] for m,n in pairs}
    records = [json.loads(x) for x in (ROOT/'results/case35-first12-r82-proofs-218.jsonl').read_text().splitlines()]
    record, = (r for r in records if r['path'] == [12,82,2704])
    pending = set(words)
    for c in record['packing']['certificates']:
        tests = obligations(positives, negatives, c['pivots'], c['flags'], 17)
        pending = {w for w in pending if not certifies(tests,w)}
    assert not pending
    print(json.dumps(dict(path=record['path'],pivot_indices=PIVOTS,packing_indices=FLAGS,
                          masks=masks,slots=[profiles[m] for m in masks],
                          arities=dict(sorted(Counter(m.bit_count() for m in masks).items())),
                          distinct_slot_pairs=len(pairs),distinct_outputs=len(words),
                          uncovered_outputs=len(pending)),separators=(',',':')))


if __name__ == '__main__':
    main()
