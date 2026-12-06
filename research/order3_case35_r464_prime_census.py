"""Count prime clauses rejecting each negative at (14,464,2512)."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
from functools import reduce
from itertools import product
from operator import or_

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def components(edges):
    pending = set(edges)
    while pending:
        group = {pending.pop()}
        wires = next(iter(group))
        while joined := {edge for edge in pending if edge & wires}:
            for edge in joined:
                wires |= edge
            pending -= joined
            group |= joined
        yield tuple(sorted(group))


def blockers(edges):
    """Partition completions by the first selected wire of an unhit edge."""
    result = set()

    def visit(mask, forbidden):
        unseen = [e & ~forbidden for e in edges if not e & mask]
        if not unseen:
            private = {e & mask for e in edges}
            if all(bit in private for bit in bits(mask)):
                assert mask not in result
                result.add(mask)
            return
        for bit in bits(min(unseen, key=int.bit_count)):
            visit(mask | bit, forbidden)
            forbidden |= bit

    visit(0, 0)
    return result


@lru_cache(maxsize=None)
def component_primes(component):
    primes = blockers(component)
    assert blockers(tuple(sorted(primes))) == set(component)
    return primes


def minimum_cover(width_of, limit):
    # A larger rejection set within budget subsumes a smaller one.
    maximal = []
    for r in sorted(width_of, key=lambda r: (-r.bit_count(), r)):
        if width_of[r] <= limit and all(r & m != r for m in maximal):
            maximal.append(r)
    choices = [[m for m in maximal if m >> i & 1] for i in range(468)]
    if not all(choices):
        return None
    order = sorted(range(468), key=lambda i: len(choices[i]))

    @lru_cache(maxsize=None)
    def cost(pending):
        if not pending:
            return 0
        row = next(i for i in order if pending >> i & 1)
        return 1 + min(cost(pending & ~m) for m in choices[row])

    return sum(cost(reduce(or_, group)) for group in components(maximal))


def replay():
    audit_root(464, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[12] | bank[22],)
    grant = children(bank)[2512]
    assert grant == bank[13] | bank[42]
    bank += (grant,)
    positives = [transpose(bank, i) for i in range(52)]
    rows = []
    all_clauses = set()
    for i in range(468):
        negative = transpose(bank, 52+i)
        edges = {p & ~negative for p in positives}
        assert 0 not in edges
        reduced = {e for e in edges if not any(s != e and s & e == s for s in edges)}
        local = [component_primes(c) for c in components(reduced)]
        masks = {reduce(or_, parts) for parts in product(*local)}
        all_clauses.update(masks)
        hist = Counter(c.bit_count() for c in masks)
        rows.append(dict(pivot=i, terms=len(reduced), widths=sorted(hist.items())))
    width_of = {}
    universe = (1 << 468) - 1
    for clause in all_clauses:
        hits = reduce(or_, (bank[bit.bit_length()-1] for bit in bits(clause)))
        assert hits & ((1 << 52) - 1) == (1 << 52) - 1
        rejected = universe & ~(hits >> 52)
        assert rejected
        width_of[rejected] = min(width_of.get(rejected, len(bank)), clause.bit_count())
    minima = {k: minimum_cover(width_of, k) for k in (17,18,19,20,len(bank))}
    assert minima == {17: None,18: 225,19: 222,20: 221,46: 221}
    covers = json.loads((Path(__file__).with_name('results') /
                        'case35-r464-width-covers-241.json').read_text())
    for width in (18, 19, 20):
        clauses = covers[str(width)]
        assert len(clauses) == minima[width]
        assert all(c in all_clauses and c.bit_count() <= width for c in clauses)
        assert all(all(c & row for c in clauses) for row in positives)
        assert all(any(not (c & transpose(bank, i+52)) for c in clauses) for i in range(468))
    return dict(rows=rows, distinct_primes=len(all_clauses), rejection_sets=len(width_of),
                minimum_clause_count=minima)


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    report = replay()
    rows = report["rows"]
    print(report["minimum_clause_count"])
    payload = json.dumps(report, separators=(',', ':'))+'\n'
    file = Path(__file__).with_name('results') / 'case35-r464-prime-census-241.json'
    if ap.parse_args().write:
        file.write_text(payload)
    else:
        assert file.read_text() == payload
    totals = [sum(n for _, n in row['widths']) for row in rows]
    print('min, max, sum:', min(totals), max(totals), sum(totals))
    print('first extremal rows:', rows[totals.index(min(totals))], rows[totals.index(max(totals))])
