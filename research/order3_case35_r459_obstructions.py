"""Check whether pair incompatibility suffices to color the rank-2511 bank."""
from collections import Counter
from functools import reduce
from itertools import combinations
import json
from operator import or_
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose
from order3_case35_r376_clause_count import separating_certificates


def check(bank):
    positives = [transpose(bank, r) for r in range(52)]
    negatives = [transpose(bank, r + 52) for r in range(468)]

    def uncovered(word):
        return all(word & p != p for p in positives)

    assert all(uncovered(x) for x in negatives)
    adjacent = [set() for _ in negatives]
    incompatible = 0
    for i, j in combinations(range(len(negatives)), 2):
        if uncovered(negatives[i] | negatives[j]):
            adjacent[i].add(j)
            adjacent[j].add(i)
        else:
            incompatible += 1

    # Each independent set of the incompatibility graph is a clique of its
    # complement. Test the union of every maximal clique (Bron-Kerbosch).
    counts = Counter()
    def visit(group, candidates, excluded):
        if not candidates and not excluded:
            assert uncovered(reduce(or_, (negatives[i] for i in group), 0))
            counts[len(group)] += 1
            return
        pivot = max(sorted(candidates | excluded), key=lambda i: len(candidates & adjacent[i]))
        for i in sorted(candidates - adjacent[pivot]):
            visit(group + [i], candidates & adjacent[i], excluded & adjacent[i])
            candidates.remove(i)
            excluded.add(i)

    visit([], set(range(len(negatives))), set())
    packed, clauses = separating_certificates(bank)
    assert len(packed) == len(clauses)
    return dict(wires=len(bank), max_positive_width=max(p.bit_count() for p in positives),
                incompatible_pairs=incompatible, maximal_compatible_groups=dict(sorted(counts.items())),
                optimum=len(packed), packed=packed, separating_clauses=clauses)


def replay():
    audit_root(459, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[22] | bank[43],)
    grant = children(bank)[2511]
    assert grant == bank[13] | bank[42]
    bank += (grant,)
    return dict(before=check(bank), after_and_19_32=check(bank + (bank[19] & bank[32],)))


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    path = Path(__file__).with_name('results') / 'case35-r459-obstructions-238.json'
    expected = json.dumps(replay(), separators=(',', ':')) + '\n'
    if args.write:
        path.write_text(expected)
    else:
        assert path.read_text() == expected
    for name, record in json.loads(expected).items():
        print(name, {k: v for k, v in record.items() if k not in ('packed', 'separating_clauses')})
