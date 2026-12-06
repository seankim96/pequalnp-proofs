"""Identify the independent grants behind the last two paths of root (14,367)."""
import json
from pathlib import Path

from order3_case35_first10_certify import audit_root
from order3_case35_first5_rank61_replay import children
from order3_case35_h19_masked_point_pairs import parent_pool

RESULTS = Path(__file__).parent / 'results'


def replay():
    audit_root(367, 14)
    base = tuple(parent_pool())
    for i, j in [(36, 37), (16, 42)]:
        base += (base[i] | base[j],)
    assert len(base) == 45
    first, second = base[14] | base[21], base[4] | base[13]
    assert first != second
    proofs = [json.loads(line) for line in
              (RESULTS / 'case35-first14-r367-fifths-proofs-234.jsonl').read_text().splitlines()]
    paths = {tuple(r['path']): r for r in proofs}
    orders = {(14, 367, 2944, 3695): (first, second), (14, 367, 3539, 2944): (second, first)}
    assert paths.keys() == orders.keys()
    menus = []
    for path, pair in orders.items():
        bank = base
        for rank, grant in zip(path[2:], pair, strict=True):
            assert children(bank)[rank] == grant
            bank += (grant,)
        assert paths[path]['targets'] == [] and paths[path]['verdict'] == 'UNSAT'
        menus.append(children(bank))
    assert len(menus[0]) == 4368 and menus[0] == menus[1]
    print('Two swapped grants on all 520 rows; identical 4,368-word fifth menu.')


if __name__ == '__main__':
    replay()
