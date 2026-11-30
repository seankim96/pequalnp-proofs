"""Match the wire-18 Lean pool cover to the guarded frontier and replay its OR floors."""
import ast
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_h19_sixth_after_third import parent_pool, supply_test


def replay():
    directory = Path(__file__).resolve().parent / 'results'
    prefix = 'case35-h19-18-19-mask2'
    left, right = frontier(directory / f'{prefix}-postmask-frontier-94.json.gz',
                           '447c9cf2509e6f6cda7b1bf246bdd52dcb7c24c5afc0a72b8ad349082abf535c')
    targets = sorted(left | right)
    records = []
    for kind in ('grouped', 'weighted'):
        with gzip.open(directory / f'{prefix}-{kind}-95.jsonl.gz', 'rt') as stream:
            records.extend(map(json.loads, stream))
    with ProcessPoolExecutor(max_workers=4) as workers:
        ranks = list(workers.map(verify, records, chunksize=4))

    module = directory.parents[1] / 'lean/PEqualNP/Research/PlaneCase35WireEighteenIrredundantPools.lean'
    source = module.read_text()
    def literal(name, type_name):
        return ast.literal_eval(source.split(f'let {name} : {type_name} := #', 1)[1].split(']', 1)[0] + ']')
    assert targets == literal('targets', 'Array Nat')
    assert [(c, d) for c, d, _ in ranks] == literal('pools', 'Array (Nat × Nat)')
    base = parent_pool()
    for name, value in [('guard', base[32]), ('anchor', base[3] & base[15])]:
        assert int(source.split(f'let {name} : Nat := ', 1)[1].splitlines()[0], 16) == value
    eligible = [supply_test([rank], 19, 18, 2) for rank in ranks]
    choices = [{j for j, test in enumerate(eligible) if test(t)} for t in targets]
    assert all(choices) and all({j} in choices for j in range(len(ranks)))
    print('products / necessary pools / minimum replayed OR floor', len(targets), len(ranks),
          min(k for _, _, k in ranks))
    print('products served by just one pool', sum(len(c) == 1 for c in choices))


if __name__ == '__main__':
    replay()
