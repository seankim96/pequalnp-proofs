"""Rebuild (9,61) from raw gates and link the Lean block lists to their witnesses."""
import ast
import json
from pathlib import Path
import re

from order3_case35_first5_rank61_replay import children, digest, survivors, unions
from order3_case35_star_packings import PREFIX13, POINT7
from order3_prefix_search import test_rows

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / 'results'


def verify_statement():
    name = 'PlaneCase35PivotTransversalNumbers'
    statement = (ROOT / 'statements' / (name + '.txt')).read_text().strip()
    source = (ROOT.parent / 'lean/PEqualNP/Research' / (name + '.lean')).read_text()
    assert f'theorem PEqualNP.Research.{name} : {statement} := by' in source
    lists = [ast.literal_eval(s) for s in re.findall(r'let blocks : List \(List Nat\) := (\[.*\])', statement)]
    old, new = [json.loads((RESULTS / file).read_bytes()) for file in
                ('case35-first8-negative-suite-212.json', 'case35-first9-negative-suite-213.json')]
    expected = [sorted(set(old['relevant_pivots']) - set(w['negatives'])) for w in old['negative_witnesses']]
    fresh = [sorted(set(new['relevant']) - set(w['subset'])) for w in new['witnesses']]
    assert lists == [sorted(expected, key=lambda x: (len(x), x)), fresh]
    assert len(fresh) == 10 and sum(map(len, fresh)) == len(set(sum(fresh, [])))


def replay():
    verify_statement()
    rows = test_rows()
    assert len(rows) == 520 and all(y == (i < 52) for i, (_, y) in enumerate(rows))
    bank = tuple(sum(((x >> j) & 1) << i for i,(x,_) in enumerate(rows)) for j in range(26))
    for is_and,a,b in (*PREFIX13,*POINT7):
        bank += (bank[a] & bank[b] if is_and else bank[a] | bank[b],)
    for rank, value in [(9, bank[31] | (bank[19] & bank[32])), (61, bank[12] | bank[42])]:
        assert unions(set(bank) | {w & bank[32] for w in bank})[rank] == value
        bank += (value,)
    frontier = {(61,):bank}
    summary = []
    for depth in ('thirds','fourths','fifths'):
        ledger = json.loads((RESULTS / f'case35-first9-{depth}-213.json').read_bytes())
        jobs = {tuple(j['path']):j for j in ledger['jobs'] if j['path'][0] == 61}
        assert jobs.keys() == frontier.keys()
        following = {}
        count = 0
        for path, cols in frontier.items():
            words = children(cols)
            job = jobs[path]
            assert job['verdict'] == 'COMPLETE' and digest(words) == job['choices_sha256']
            assert len(words) == job['count']
            hits = survivors(cols,words,19-len(path))
            assert hits == job['survivors']
            following.update({(*path,r):(*cols,words[r]) for r in hits})
            count += len(words)
        summary.append(dict(level=depth,nodes=len(jobs),choices=count,survivors=len(following)))
        frontier = following
    assert not frontier
    return summary


if __name__ == '__main__':
    print(json.dumps(replay(),separators=(',',':')))
