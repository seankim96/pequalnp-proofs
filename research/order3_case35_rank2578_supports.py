"""Reconstruct all wire supports admitting a monotone separator at (14,169,2578)."""
from itertools import product
from pathlib import Path
import json

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose


def minimal(masks):
    return sorted(m for m in masks if not any(t != m and t & m == t for t in masks))


def certificate():
    audit_root(169, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[8] | bank[43],)
    assert children(bank)[2578] == bank[13] | bank[42]
    bank += (bank[13] | bank[42],)
    pos = [transpose(bank, i) for i in range(52)]
    neg = [transpose(bank, i) for i in range(52, 520)]
    witnesses = {}
    for i, j in product(range(len(pos)), range(len(neg))):
        witnesses.setdefault(pos[i] & ~neg[j], (i, j))
    differences = sorted(witnesses)
    blockers = minimal(differences)
    supports = [0]
    for d in blockers:
        supports = minimal({s | (1 << j) for s in supports for j in range(46) if d >> j & 1})
    for s in supports:
        # The monotone extension is the upward closure of the projected positive rows.
        assert all((x & s) & ~y for x in pos for y in neg)
        for j in range(46):
            if s >> j & 1:
                assert any(d & (s ^ (1 << j)) == 0 for d in differences)
    # Independent replay: fix forced singletons, enumerate all combinations of
    # coordinates in the remaining clauses, then test deletion of each bit.
    forced = sum(d for d in blockers if d.bit_count() == 1)
    residual = [d for d in blockers if not d & forced]
    active = sorted({1 << j for d in residual for j in range(46) if d & (1 << j)})
    enumerated = set()
    for choices in product((False, True), repeat=len(active)):
        s = sum(bit for bit, selected in zip(active, choices) if selected)
        if all(s & d for d in residual) and all(
                any(s & d == bit for d in residual) for bit in active if s & bit):
            enumerated.add(s | forced)
    assert enumerated == set(supports)
    return dict(forced=forced, residual_bits=len(active), path=[14,169,2578], differences=differences, blockers=blockers,
                witnesses=[witnesses[d] for d in blockers], supports=supports)


if __name__ == '__main__':
    data = certificate()
    statement = Path(__file__).with_name('statements') / 'PlaneCase35Rank2578SupportClassification.txt'
    for line, (var, key) in zip(statement.read_text().splitlines()[:3],
                                [('ds', 'differences'), ('bs', 'blockers'), ('bases', 'supports')], strict=True):
        assert line.strip() == f"let {var} : List (BitVec 46) := {data[key]}"
    print(json.dumps(data, separators=(',', ':')))
