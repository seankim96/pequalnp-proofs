"""Verify integer dual bounds and a common CNF witness at (14,468,2511)."""
import json
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose
from order3_case35_r466_literal_frontier import rejection_sets


def replay():
    audit_root(468, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[8] | bank[22],)
    bank += (children(bank)[2511],)
    positives = [transpose(bank, i) for i in range(52)]
    negatives = [transpose(bank, i + 52) for i in range(468)]
    costs, prime_count = rejection_sets(bank, positives, negatives)
    data = json.loads((Path(__file__).with_name('results') /
                       'case35-r468-cover-dual-243.json').read_text())
    witness = data['witness']
    assert len(witness) == len(set(witness))
    assert all(0 < c < 1 << len(bank) for c in witness)
    assert all(all(p & c for c in witness) for p in positives)
    assert all(any(n & c == 0 for c in witness) for n in negatives)
    for label in ('clauses', 'literals'):
        price = data[label]
        assert len(price) == len(negatives)
        assert all(type(v) is int and v >= 0 for v in price)
        for mask, cheapest in costs.items():
            charge = sum(v for i, v in enumerate(price) if mask >> i & 1)
            assert charge <= (1 if label == 'clauses' else cheapest.bit_count())
        total = len(witness) if label == 'clauses' else sum(c.bit_count() for c in witness)
        assert total == sum(price)
        print(label, total)
    print('distinct primes', prime_count, 'rejection sets', len(costs))


if __name__ == '__main__':
    replay()
