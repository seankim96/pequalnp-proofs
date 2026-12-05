"""Reconstruct the rank-2647 CNF clause witnesses on the standard 520 test rows."""
import ast
from pathlib import Path
import re

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose


def replay():
    audit_root(174, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[8] | bank[12],)
    assert children(bank)[2647] == bank[13] | bank[42]
    bank += (bank[13] | bank[42],)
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
    assert len(selected) == 221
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
    root = Path(__file__).resolve().parents[1]
    stem = "PlaneCase35Rank2647Cnf"
    stmt = (root / "research/statements" / (stem + ".txt")).read_text()
    proof = (root / "lean/PEqualNP/Research" / (stem + ".lean")).read_text()
    def list_field(src, name):
        field = re.search(rf"(?:let|def) {name} : List \(BitVec 46\) := (\[[0-9,\s]+\])", src)
        assert field, name
        return ast.literal_eval(field.group(1))
    for src in (stmt, proof):
        assert list_field(src, "positives") == positives
        assert list_field(src, "negatives") == negatives
    assert list_field(proof, "clauses") == clauses
    packed = [w for i in range((len(words) + 15) // 16) for w in list_field(proof, f"block{i}")]
    assert packed == words
    print(f"{len(bank)} wires, {len(positives)} positives, {len(negatives)} negatives; "
          f"{len(words)} packed negatives, {len(words)*(len(words)-1)//2} incompatible pairs, "
          f"{len(clauses)} clauses separating all 520 rows")


if __name__ == "__main__":
    replay()
