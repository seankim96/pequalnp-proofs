"""Find disjoint compatibility classes and a matching lower certificate for a flat DNF."""
from functools import reduce
from itertools import combinations
from operator import and_
from pathlib import Path
import json

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose


def classify():
    audit_root(82, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37], bank[12] | bank[0])
    third = children(bank)[2641]
    assert third == bank[13] | bank[42]
    bank += (third,)
    positives = [transpose(bank, i) for i in range(52)]
    negatives = [transpose(bank, i) for i in range(52, 520)]

    def rejects_all(mask):
        return all(mask & ~negative for negative in negatives)

    pairs = [(i, j) for i, j in combinations(range(52), 2)
             if rejects_all(positives[i] & positives[j])]
    groups = []
    for i in range(52):
        neighbors = [j for j in range(52) if j == i or tuple(sorted((i, j))) in pairs]
        if neighbors not in groups:
            groups.append(neighbors)
    assert sorted(i for group in groups for i in group) == list(range(52))
    masks = [reduce(and_, (positives[i] for i in group)) for group in groups]
    assert all(rejects_all(mask) for mask in masks)
    assert all(any(mask & p == mask for mask in masks) for p in positives)
    anchors = [positives[group[0]] for group in groups]
    pending = {a & b for a, b in combinations(anchors, 2)}
    pivots = []
    while pending:
        i = max(range(468), key=lambda j: sum(not (m & ~negatives[j]) for m in pending))
        covered = {m for m in pending if not (m & ~negatives[i])}
        assert covered
        pivots.append(i)
        pending -= covered
    # A pivot covering a maximal intersection also covers its subsets.
    common = {a & b for a, b in combinations(anchors, 2)}
    maxima = sorted(m for m in common if not any(m != t and m & t == m for t in common))
    signatures = {sum(1 << i for i, m in enumerate(maxima) if m & n == m) for n in negatives}
    maximal_signatures = [s for s in signatures if not any(s != t and s & t == s for t in signatures)]
    full = (1 << len(maxima)) - 1
    assert len(maximal_signatures) >= 3 and len(pivots) == 4
    assert all(a | b | c != full for a, b, c in combinations(maximal_signatures, 3))
    return dict(common_maxima=len(maxima), maximal_signatures=len(maximal_signatures),
                minimum_pivots_for_anchors=len(pivots), path=[14, 82, 2641], groups=groups, masks=masks, anchors=anchors,
                pivots=pivots, negatives=[negatives[i] for i in pivots], compatible_pairs=len(pairs))


if __name__ == '__main__':
    cert = classify()
    statement = (Path(__file__).with_name('statements') / 'PlaneCase35Rank2641DnfBound.txt').read_text()
    assert statement.splitlines()[:2] == [
        'let ps : List Nat := ' + str(cert['anchors']),
        '  let ns : List Nat := ' + str(cert['negatives'])]
    print(json.dumps(cert, separators=(',', ':')))
