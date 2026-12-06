"""Verify the exact clause-count / AND-use tradeoff on two fixed banks."""
from pathlib import Path
import json
from order3_case35_first10_certify import audit_root, children, parent_pool, transpose
from order3_case35_r376_clause_count import separating_certificates


def check(bank, certificate):
    n = len(bank)
    extended = bank + (bank[19] & bank[32],)
    positives = [transpose(extended, r) for r in range(52)]
    negatives = [transpose(extended, r + 52) for r in range(468)]
    marked = [c for c in certificate if c >> n]
    ordinary = [c for c in certificate if not c >> n]
    assert len(marked) == 36 and len(ordinary) == 149
    assert all(0 <= c < 1 << (n+1) for c in certificate)
    # The two independently checked packings yield lower bounds 221 before
    # adding the AND and 185 afterwards, for every separating CNF.
    for wires, lower in [(bank, 221), (extended, 185)]:
        packed, _ = separating_certificates(wires)
        assert len(packed) == lower

    # Eliminate one marked occurrence at a time. The checked Lean theorem
    # implies that any CNF with m clauses and u marked clauses has m+u >= 221.
    for budget in range(37):
        clauses = ordinary + marked[:budget]
        for clause in marked[budget:]:
            base = clause ^ (1 << n)
            clauses.extend((base | (1 << 19), base | (1 << 32)))
        assert len(clauses) == 221 - budget
        assert sum(c >> n for c in clauses) == budget
        assert all(all(c & p for p in positives) for c in clauses)
        assert all(any(c & r == 0 for c in clauses) for r in negatives)
    print(f'{n} old wires: all 37 budgets verified')


if __name__ == '__main__':
    audit_root(461, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[22] | bank[42],)
    data = json.loads((Path(__file__).with_name('results') / 'case35-r461-clause-uses-239.json').read_text())
    for rank, a, b in [(2516, 12, 13), (3539, 5, 10)]:
        word = children(bank)[rank]
        assert word == bank[a] | bank[b]
        bank += (word,)
        check(bank, data[str(len(bank))])
