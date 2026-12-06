"""Reconstruct the rank-2572 CNF clause witnesses on the standard 520 test rows."""
from pathlib import Path
import json

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose


def separating_certificates(bank):
    positives = [transpose(bank, row) for row in range(52)]
    negatives = [transpose(bank, row + 52) for row in range(468)]

    # Two rejected rows can share a clause only when their union contains
    # no accepted row. Greedily build a clique of incompatible pairs.
    graph = [sum(1 << j for j, y in enumerate(negatives)
                 if any(p & (x | y) == p for p in positives)) for x in negatives]
    assert all(not (adj >> i & 1) for i, adj in enumerate(graph))
    remaining = (1 << len(negatives)) - 1
    selected = []
    while remaining:
        i = max((j for j in range(len(graph)) if remaining >> j & 1),
                key=lambda j: (graph[j] & remaining).bit_count())
        selected.append(i)
        remaining &= graph[i]
    words = [negatives[i] for i in selected]
    assert all(any(p & (x | y) == p for p in positives)
               for i, x in enumerate(words) for y in words[i+1:])
    # One cluster per packed negative. The complement of a cluster union is
    # a clause rejecting the whole cluster. Keep every positive outside it.
    unions = words.copy()
    def can_join(row, union):
        return all(p & (row | union) != p for p in positives)

    slots = {i: {j for j, u in enumerate(unions) if can_join(negatives[i], u)}
             for i in set(range(len(negatives))) - set(selected)}
    while slots:
        i = min(slots, key=lambda k: (len(slots[k]), k))
        candidates = slots.pop(i)
        assert candidates
        row = negatives[i]
        j = min(candidates, key=lambda k: ((unions[k] | row).bit_count(), k))
        unions[j] |= row
        for k, available in slots.items():
            if j in available and not can_join(negatives[k], unions[j]):
                available.remove(j)
    clauses = [u ^ ((1 << len(bank)) - 1) for u in unions]
    assert all(all(c & p for c in clauses) for p in positives)
    assert all(any(c & n == 0 for c in clauses) for n in negatives)
    return selected, clauses


def replay():
    audit_root(376, 14)
    bank = tuple(parent_pool())
    base = bank
    bank += (bank[36] | bank[37],)
    bank += (bank[2] | bank[16],)
    assert children(bank)[2572] == bank[13] | bank[42]
    bank += (bank[13] | bank[42],)
    selected, clauses = separating_certificates(bank)
    assert len(selected) == len(clauses) == 221
    positives = [transpose(bank, i) for i in range(52)]
    negatives = [transpose(bank, i + 52) for i in range(468)]
    # Inline the three OR wires and check every translated clause on every row.
    original = [transpose(base, i) for i in range(520)]
    granted = positives + negatives
    for clause in clauses:
        c = clause
        for out, a, b in [(45,13,42), (44,2,16), (43,36,37)]:
            if c & (1 << out):
                c = (c ^ (1 << out)) | (1 << a) | (1 << b)
        assert all(bool(clause & g) == bool(c & r) for g, r in zip(granted, original, strict=True))
    return dict(packed_negative_indices=selected, separating_clauses=clauses)


if __name__ == '__main__':
    from sys import argv
    result = replay()
    recorded = Path(__file__).parent / 'results/case35-r376-cnf-236.json'
    if argv[1:] == ['--write']:
        recorded.write_text(json.dumps(result) + '\n')
    else:
        assert json.loads(recorded.read_text()) == result
    print('221 incompatible negatives and 221 separating clauses, before and after the grants.')
