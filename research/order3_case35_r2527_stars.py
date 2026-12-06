"""Replay exact clause counts with two alternative full shared-guard banks."""
import json
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose
from order3_case35_r376_clause_count import separating_certificates


def check_star(bank, guard, optimum, certificate):
    size = len(bank)
    full = bank + tuple(bank[guard] & wire for wire in bank)
    on = [transpose(full, i) for i in range(52)]
    off = [transpose(full, 52 + i) for i in range(468)]
    packing, _ = separating_certificates(full)
    assert len(packing) == optimum == len(certificate)
    assert all(0 <= c < 1 << (2 * size) for c in certificate)
    simple = [c for c in certificate if c >> size == 0]
    marked = [c for c in certificate if c >> size]
    assert len(marked) == 221 - optimum
    for used in range(len(marked) + 1):
        clauses = simple + marked[:used]
        for clause in marked[used:]:
            old = clause % (1 << size)
            partners = clause >> size
            clauses.extend((old | (1 << guard), old | partners))
        assert sum(bool(c >> size) for c in clauses) == used
        assert len(clauses) == 221 - used
        assert all(all(c & row for c in clauses) for row in on)
        assert all(any(c & row == 0 for c in clauses) for row in off)
    print(f'Guard {guard}: verified {len(marked)+1} budgets, minimum {optimum}')


if __name__ == '__main__':
    audit_root(461, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[22] | bank[42],)
    word = children(bank)[2527]
    assert word == bank[13] | bank[15]
    bank += (word,)
    old_packing, _ = separating_certificates(bank)
    assert len(old_packing) == 221
    data = json.loads((Path(__file__).with_name('results') / 'case35-r2527-stars-240.json').read_text())
    for guard, optimum in [(19, 170), (32, 160)]:
        check_star(bank, guard, optimum, data[str(guard)])
