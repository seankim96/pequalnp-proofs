"""Replay the three surviving joins and their sharp simultaneous OR cost."""
import json
from itertools import combinations_with_replacement
from pathlib import Path

from order3_case35_first10_certify import audit_root
from order3_case35_first5_rank61_replay import children
from order3_case35_grant1584_packing import transpose
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_rank3_third_or import digest

ROOT = Path(__file__).resolve().parent
NAME = 'PlaneCase35R220TriangleCost'


def meets(bank):
    """All conjunctions of supplied signatures, including the empty conjunction."""
    result = {7}
    for word in bank:
        result.update([word & v for v in result])
    return frozenset(result | {0})


def replay():
    audit_root(220, 14)
    bank = tuple(parent_pool())
    for left, right in [(36, 37), (8, 11)]:
        bank += (bank[left] | bank[right],)
    words = children(bank)
    flags = [0, 32, 19]
    rows = [transpose(bank, flag) for flag in flags]
    statement = (ROOT / 'statements' / f'{NAME}.txt').read_text().strip()
    assert all(f'bits {row:#x}' in statement for row in rows)
    assert statement in (ROOT.parent / 'lean/PEqualNP/Research' / f'{NAME}.lean').read_text()
    record = json.loads((ROOT / 'results/case35-first14-r220-parent-proofs-233.jsonl').read_text())
    ranks = [2648, 2994, 3015]
    pairs = [(13, 42), (21, 42), (13, 21)]
    assert record['targets'] == ranks and record['packing']['sha256'] == digest(words)
    assert all(words[i] == (bank[a] | bank[b]) for i, (a, b) in zip(ranks, pairs, strict=True))
    project = lambda word: sum(((word >> i) & 1) << k for k, i in enumerate(flags))
    targets = {project(words[i]) for i in ranks}
    assert targets == {3, 5, 6}
    states = {meets(map(project, bank))}
    assert len(bank) == 45 and not targets.intersection(next(iter(states)))
    for _ in range(2):
        states = {meets((*s, a | b)) for s in states for a, b in combinations_with_replacement(s, 2)}
    assert not any(targets <= s for s in states)
    print('Three explicit joins suffice on all 520 rows. Two ORs fail already on flags 0, 32, 19.')


if __name__ == '__main__':
    replay()
