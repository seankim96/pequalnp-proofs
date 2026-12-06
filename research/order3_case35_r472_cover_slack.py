"""Verify integer dual bounds and a common CNF witness at (14,472,2510)."""
import json
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose
from order3_case35_r466_literal_frontier import rejection_sets


def optimal_patterns(options, priced, tight):
    """Count joint optima up to equality of their negative rejection sets."""
    from functools import lru_cache
    from itertools import combinations
    variables = sorted(tight)
    ids = {s: i + 1 for i, s in enumerate(variables)}
    cnf = set()
    for masks, exact in zip(options, priced):
        row = sorted(ids[s] for s in masks)
        cnf.add(tuple(row))
        if exact:
            cnf.update((-a, -b) for a, b in combinations(row, 2))

    @lru_cache(maxsize=None)
    def solve(formula, free):
        # Disjoint decision branches count every assignment exactly once.
        if () in formula:
            return 0
        if not formula:
            return 2 ** len(free)
        clause = min(formula, key=lambda c: (len(c), c))
        var = abs(clause[0])
        choices = clause if len(clause) == 1 else (var, -var)
        total = 0
        for lit in choices:
            rest = frozenset(tuple(k for k in c if k != -lit)
                             for c in formula if lit not in c)
            total += solve(rest, free - {var})
        return total

    # Solve independent components of the variable-clause incidence graph.
    neighbors = {v: {v} for v in ids.values()}
    for clause in cnf:
        group = {abs(k) for k in clause}
        for v in group:
            neighbors[v].update(group)
    unseen = set(neighbors)
    count = 1
    forced = possible = 0
    while unseen:
        pending = [min(unseen)]
        group = set()
        while pending:
            v = pending.pop()
            if v not in group:
                group.add(v)
                pending.extend(neighbors[v] - group)
        unseen -= group
        free = frozenset(group)
        formula = frozenset(c for c in cnf if abs(c[0]) in free)
        local = solve(formula, free)
        assert local > 0
        count *= local
        for v in group:
            used = solve(formula | {(v,)}, free)
            possible += int(used > 0)
            forced += int(used == local)
        solve.cache_clear()
    return count, forced, possible


def replay():
    audit_root(472, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[2] | bank[22],)
    bank += (children(bank)[2510],)
    positives = [transpose(bank, i) for i in range(52)]
    negatives = [transpose(bank, i + 52) for i in range(468)]
    costs, prime_count = rejection_sets(bank, positives, negatives)
    data = json.loads((Path(__file__).with_name('results') /
                       'case35-r472-cover-slack-244.json').read_text())
    witness = data['witness']
    assert len(witness) == len(set(witness))
    assert all(0 < c < 1 << len(bank) for c in witness)
    assert all(all(p & c for c in witness) for p in positives)
    assert all(any(n & c == 0 for c in witness) for n in negatives)
    tight = set(costs)
    for label in ('clauses', 'literals'):
        price = data[label]
        assert len(price) == len(negatives)
        assert all(type(v) is int and v >= 0 for v in price)
        for mask, cheapest in costs.items():
            charge = sum(v for i, v in enumerate(price) if mask >> i & 1)
            capacity = 1 if label == 'clauses' else cheapest.bit_count()
            assert charge <= capacity
            if charge < capacity:
                tight.discard(mask)
        total = len(witness) if label == 'clauses' else sum(c.bit_count() for c in witness)
        assert total == sum(price)
        print(label, total)
    options = [{s for s in tight if (s >> i) & 1} for i in range(len(negatives))]
    forced = {next(iter(o)) for o in options if len(o) == 1}
    assert all(options)
    witness_masks = {sum((n & c == 0) << i for i, n in enumerate(negatives))
                     for c in witness}
    assert forced <= witness_masks <= tight
    print('jointly tight rejection sets', len(tight), 'forced by unique row', len(forced))
    priced = [a + b > 0 for a, b in zip(data['clauses'], data['literals'])]
    count, mandatory, possible = optimal_patterns(options, priced, tight)
    print('optimal patterns', count, 'mandatory classes', mandatory, 'possible classes', possible)
    print('distinct primes', prime_count, 'rejection sets', len(costs))


if __name__ == '__main__':
    replay()
