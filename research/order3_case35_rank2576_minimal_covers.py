"""Rebuild the two extremal DNFs and compare their inputs with the Lean statement."""
import json
from functools import reduce
from operator import and_, or_
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose


def contains(row, mask):
    return row & mask == mask


def classify():
    audit_root(61, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37], bank[12] | bank[42])
    third = children(bank)[2576]
    assert third == bank[8] | bank[22]
    bank += (third,)
    assert len(bank) == 46
    positives = [transpose(bank, i) for i in range(52)]
    negatives = [transpose(bank, 52 + i) for i in range(468)]
    pivots = [negatives[i] for i in [46, 198]]

    # A conjunction rejecting both pivots contains a bit missing at each pivot.
    missing = [[1 << i for i in range(46) if not row & (1 << i)] for row in pivots]
    pairs = {a | b for a in missing[0] for b in missing[1]}
    supports = {sum(1 << i for i, row in enumerate(positives) if contains(row, m))
                for m in pairs}
    maximal = sorted(s for s in supports if not any(s != t and contains(t, s) for t in supports))
    groups = []
    for support in maximal:
        others = reduce(or_, (s for s in maximal if s != support), 0)
        groups.append([i for i in range(52) if (support & ~others) & (1 << i)])
    assert len(groups) == 18 and all(groups)
    cores = [reduce(and_, (positives[i] for i in group)) for group in groups]
    for j, group in enumerate(groups):
        for k, other in enumerate(groups):
            if j != k:
                assert all(any(contains(n, positives[group[0]] & positives[i]) for n in pivots)
                           for i in other)
    orphan, = [i for i, row in enumerate(positives) if not any(contains(row, c) for c in cores)]

    choices = []
    for j in range(18):
        menu = cores.copy()
        menu[j] &= positives[orphan]
        rejects = [i for i, row in enumerate(negatives)
                   if not any(contains(row, m) for m in menu)]
        if {46, 198} <= set(rejects):
            assert all(any(contains(row, m) for m in menu) for row in positives)
            choices.append(dict(group=j, masks=menu, rejected=rejects, false_positives=468-len(rejects)))
    left, right = choices
    lset, rset = (set(c['rejected']) for c in choices)
    assert lset - rset and rset - lset
    statement = Path(__file__).with_name('statements') / 'PlaneCase35Rank2576MinimalCovers.txt'
    bindings = [line.strip() for line in statement.read_text().splitlines()[:4]]
    for line, name, values in zip(bindings, ['ps', 'ns', 'L', 'R'],
                                  [positives, pivots, left['masks'], right['masks']], strict=True):
        assert line == f'let {name} : List Nat := {values}'
    return dict(path=[14, 61, 2576], bank_size=len(bank), pivot_indices=[46, 198],
                positive_groups=groups, uncovered_positive=orphan, choices=choices)


if __name__ == '__main__':
    print(json.dumps(classify(), separators=(',', ':')))
