"""Reconstruct and classify the prime clauses for Case 35 ranks (14,180,2645), pivot 104."""
from collections import Counter
from itertools import product
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose


def minimal(masks):
    masks = set(masks)
    return {x for x in masks if not any(x != y and x & y == y for y in masks)}


def wires(mask):
    return [i for i in range(46) if mask >> i & 1]


def replay():
    audit_root(180, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37], bank[2] | bank[8])
    assert children(bank)[2645] == bank[13] | bank[42]
    bank += (bank[13] | bank[42],)
    positives = [transpose(bank, row) for row in range(52)]
    pivot = transpose(bank, 52 + 104)
    edges = minimal(p & ~pivot for p in positives)
    assert len(edges) == 19

    # One literal per minimal edge suffices to enumerate every prime clause.
    clauses = {0}
    for edge in sorted(edges):
        clauses = minimal(c | (1 << k) for c in clauses for k in wires(edge))
    forced = sum(e for e in edges if e.bit_count() == 1)
    factors = [[(27,), (3, 9)], [(15,), (34,)], [(0,), (36,), (43,)],
               [(45,)] + list(product((13, 30), (7, 42)))]
    factored = {forced | sum(1 << k for part in choice for k in part)
                for choice in product(*factors)}
    assert factored == clauses
    for c in clauses:
        assert c & pivot == 0 and all(c & p for p in positives)
        assert all(any((c ^ (1 << k)) & p == 0 for p in positives) for k in wires(c))
    counts = Counter(c.bit_count() for c in clauses)
    assert counts == {17: 6, 18: 30, 19: 24}
    root = Path(__file__).resolve().parents[1]
    stem = 'PlaneCase35R180PrimeClauses'
    stmt = (root / 'research/statements' / (stem + '.txt')).read_text().strip()
    proof = (root / 'lean/PEqualNP/Research' / (stem + '.lean')).read_text()
    assert stmt in proof and str([wires(p) for p in positives]) in stmt
    assert str(wires(~pivot)) in stmt and str(wires(forced)) in stmt
    print("19 minimal positive differences; 60 prime clauses:", dict(sorted(counts.items())))


if __name__ == '__main__':
    replay()
