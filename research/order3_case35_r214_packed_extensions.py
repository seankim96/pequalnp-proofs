"""Replay the eleven single-pivot packings used by PlaneCase35R214PackedExtensions."""
from itertools import combinations
import json
from pathlib import Path

from order3_case35_first10_certify import audit_root
from order3_case35_first5_rank61_replay import children
from order3_case35_grant1584_packing import transpose
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_rank3_third_or import digest

ROOT = Path(__file__).resolve().parent
NAME = 'PlaneCase35R214PackedExtensions'


def replay():
    audit_root(214, 14)
    bank = tuple(parent_pool())
    for a, b in [(36, 37), (0, 11)]:
        bank += (bank[a] | bank[b],)
    choices = children(bank)
    assert choices[2640] == bank[13] | bank[42]
    record = json.loads((ROOT / 'results/case35-first14-r214-parent-proofs-232.jsonl').read_text())
    assert record['path'] == [14, 214] and record['packing']['sha256'] == digest(choices)
    table = []
    blocked = set()
    for certificate in record['packing']['certificates']:
        if len(certificate['pivots']) != 1:
            continue
        pivot_id, = certificate['pivots']
        ids, = certificate['flags']
        assert len(set(ids)) == len(ids) == 19 and all(0 <= i < 52 for i in ids)
        rows = [transpose(bank, i) for i in ids]
        pivot = transpose(bank, 52 + pivot_id)
        assert all((a & b & ~pivot) == 0 for a, b in combinations(rows, 2))
        table.append(f'({rows}, {pivot})')
        mask = sum(1 << i for i in ids)
        survivor = choices[2640]
        assert not ((survivor >> (52 + pivot_id)) & 1)
        assert (survivor & mask).bit_count() == 2
        blocked.update(i for i, w in enumerate(choices)
                       if ((w >> (52 + pivot_id)) & 1) or (w & mask).bit_count() <= 1)
    statement = (ROOT / 'statements' / f'{NAME}.txt').read_text().strip()
    assert statement.startswith('let packs : List (List Nat × Nat) := [' + ',\n    '.join(table) + ']\n')
    assert statement in (ROOT.parent / 'lean/PEqualNP/Research' / f'{NAME}.lean').read_text()
    assert (len(bank), len(table), len(choices), len(blocked)) == (45, 11, 4288, 4039)
    assert 2640 not in blocked
    print('4039 distinct third grants excluded by eleven single-pivot packings')


if __name__ == '__main__':
    replay()
