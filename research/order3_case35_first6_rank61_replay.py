"""Check the first eight second ranks at first OR(31,36) from raw labeled inputs."""
import ast
import json
import re
from itertools import combinations

from order3_case35_first5_rank61_replay import ROOT, children, digest, survivors, unions
from order3_case35_star_packings import POINT7, PREFIX13
from order3_prefix_search import test_rows


def replay():
    rows = test_rows()
    bank = tuple(sum(((x >> j) & 1) << i for i, (x, _) in enumerate(rows)) for j in range(26))
    assert len(rows) == 520 and all(y == (i < 52) for i, (_, y) in enumerate(rows))
    for is_and, a, b in (*PREFIX13, *POINT7):
        bank += ((bank[a] & bank[b]) if is_and else (bank[a] | bank[b]),)
    def physical(columns):
        return unions(set(columns) | {w & columns[32] for w in columns})
    first = physical(bank)[6]
    assert first == bank[31] | bank[36]
    bank += (first,)
    seconds = physical(bank)
    assert seconds[61] == bank[12] | bank[42]
    active = {}
    for tag in ('thirds', 'fourths', 'fifths'):
        batch = json.loads((ROOT / f'case35-first6-{tag}-209.json').read_bytes())
        if tag == 'thirds':
            roots = json.loads((ROOT / batch['parent']).read_bytes())['remaining_indices'][:8]
            active = {(r,): (*bank, seconds[r]) for r in roots}
        assert set(active) == {tuple(j['path']) for j in batch['jobs']}
        next_level = {}
        for job in batch['jobs']:
            path = tuple(job['path'])
            cols = active[path]
            choices = children(cols)
            assert len(choices) == job['count'] and digest(choices) == job['choices_sha256']
            keep = survivors(cols, choices, 19-len(path))
            assert job['verdict'] == 'COMPLETE' and keep == job['survivors']
            if path == (61,):
                cert = json.loads((ROOT / 'case35-first6-r61-packs-209.json').read_bytes())
                name = 'PlaneCase35First6Second61GrantHits'
                stmt = (ROOT.parent / 'statements' / (name + '.txt')).read_text().strip()
                proof = (ROOT.parents[1] / 'lean/PEqualNP/Research' / (name + '.lean')).read_text()
                assert 'theorem PEqualNP.Research.' + name + ' :\n  ' + stmt + ' := by' in proof
                def packed(i):
                    return sum(((w >> i) & 1) << j for j, w in enumerate(cols))
                def literal(pattern):
                    return ast.literal_eval(re.search(pattern, stmt)[1])
                assert literal(r'positive : List Nat := (\[.*\])') == [packed(i) for i in range(52)]
                assert literal(r'fun r => \((\[.*?\]) : List Nat') == [packed(52+r) for r in cert['pivots']]
                assert literal(r'\(\((\[\[.*?\]\]) : List') == [[packed(i) for i in pack] for pack in cert['packing_rows']]
                candidates = set(range(len(choices)))
                for pivot, flags in zip(cert['pivots'], cert['packing_rows'], strict=True):
                    assert len(set(flags)) == len(flags) == 19 and all(0 <= f < 52 for f in flags)
                    assert all(not (packed(i) & packed(j) & ~packed(52+pivot)) for i,j in combinations(flags,2))
                    mask = sum(1 << i for i in flags)
                    candidates &= {k for k,w in enumerate(choices) if not (w >> (52+pivot) & 1) and (w & mask).bit_count() >= 2}
                assert len(candidates) == cert['retained'] and set(keep) <= candidates
            for rank in keep:
                next_level[(*path, rank)] = (*cols, choices[rank])
        print(tag, len(active), sum(j['count'] for j in batch['jobs']), len(next_level), flush=True)
        active = next_level
    assert not active


if __name__ == '__main__':
    replay()
