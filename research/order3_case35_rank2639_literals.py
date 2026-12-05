"""Construct a minimum-literal flat monotone DNF and replay the anchor certificate."""
from functools import reduce
from itertools import combinations
import json
from operator import and_
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose


def certificate():
    audit_root(162, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37], bank[0] | bank[2])
    assert children(bank)[2639] == bank[13] | bank[42]
    bank += (bank[13] | bank[42],)
    pos = [transpose(bank, i) for i in range(52)]
    neg = [transpose(bank, i) for i in range(52, 520)]

    def safe(mask):
        return all(mask & ~row for row in neg)

    groups = []
    for p in pos:
        group = [i for i, q in enumerate(pos) if safe(p & q)]
        if group not in groups:
            groups.append(group)
    assert sorted(i for g in groups for i in g) == list(range(52))
    masks, anchors = [], []
    for group in groups:
        common = reduce(and_, (pos[i] for i in group))
        # Choose a minimum-width conjunction for this entire group.
        bits = [1 << j for j in range(46) if common & (1 << j)]
        term = next(sum(s) for k in range(1, len(bits)+1) for s in combinations(bits, k) if safe(sum(s)))
        masks.append(term)
        # Prefer an anchor that no safe one-literal term can accept.
        def needs_two(i):
            return not any(pos[i] & (1 << j) and safe(1 << j) for j in range(46))
        index = max(group, key=needs_two)
        anchors.append((needs_two(index), index))
    anchors.sort(key=lambda pair: (not pair[0], pair[1]))
    ids = [i for _, i in anchors]
    heavy = sum(weight for weight, _ in anchors)
    assert (len(ids), heavy) == (44, 39)
    required = {pos[i] & pos[j] for i, j in combinations(ids, 2)}
    required.update(1 << j for i in ids[:heavy] for j in range(46) if pos[i] & (1 << j))
    obligations = sorted(m for m in required if not any(m != t and m & t == m for t in required))
    pivots = []
    while required:
        pivot = max(range(468), key=lambda r: sum(not (mask & ~neg[r]) for mask in required))
        covered = {mask for mask in required if not mask & ~neg[pivot]}
        assert covered
        required -= covered
        pivots.append(pivot)
    assert all(any(m & x == m for m in masks) for x in pos)
    assert all(safe(m) for m in masks) and sum(m.bit_count() for m in masks) == len(ids)+heavy
    # Check whether three negative rows could certify the same anchors and costs.
    covers = [sum(1 << j for j, mask in enumerate(obligations) if mask & row == mask)
              for row in neg]
    containing = [sum(1 << i for i, c in enumerate(covers) if c & (1 << j))
                  for j in range(len(obligations))]
    full = (1 << len(obligations)) - 1
    pair_covers = {a | b for a, b in combinations(covers, 2)}
    for pair in pair_covers:
        missing = full ^ pair
        third = (1 << len(neg)) - 1
        while missing and third:
            bit = missing & -missing
            third &= containing[bit.bit_length() - 1]
            missing ^= bit
        assert not third
    four = [0, 138, 223, 447]
    assert all(any(mask & ~neg[r] == 0 for r in four) for mask in obligations)
    return dict(minimum_pivot_witness=four, maximal_obligations=len(obligations),
                distinct_pair_covers=len(pair_covers), path=[14,162,2639], groups=groups, masks=masks, anchors=ids, heavy=heavy,
                pivots=pivots, positive_masks=[pos[i] for i in ids], negative_masks=[neg[i] for i in pivots])


if __name__ == '__main__':
    data = certificate()
    stmt = Path(__file__).with_name('statements') / 'PlaneCase35Rank2639LiteralCost.txt'
    assert stmt.read_text().splitlines()[:2] == [
        'let ps : List Nat := ' + str(data['positive_masks']),
        '  let ns : List Nat := ' + str(data['negative_masks'])]
    print(json.dumps(data, separators=(',', ':')))
