"""Match the Lean pool cover to the guarded frontier and replay its OR floors."""
import argparse
import ast
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_h19_sixth_after_third import parent_pool, supply_test


from order3_case35_mask_three_profile_minimum import FRONTIERS, frontier_path
from order3_case35_masked_certificate_cover import minimum_cover


def replay(wire=18):
    directory = Path(__file__).resolve().parent / 'results'
    checkpoint, digest, name = FRONTIERS[wire]
    path = frontier_path(directory, wire, checkpoint)
    prefix = path.name.split('-postmask-frontier-')[0]
    left, right = frontier(path, digest)
    targets = sorted(left | right)
    records = []
    for kind in ('grouped', 'weighted'):
        with gzip.open(directory / f'{prefix}-{kind}-{checkpoint + 1}.jsonl.gz', 'rt') as stream:
            records.extend(map(json.loads, stream))
    with ProcessPoolExecutor(max_workers=4) as workers:
        ranks = list(workers.map(verify, records, chunksize=4))

    label = 'MinimumPools' if wire in (20, 24) else 'IrredundantPools'
    module = directory.parents[1] / f'lean/PEqualNP/Research/PlaneCase35Wire{name}{label}.lean'
    source = module.read_text()
    def literal(name, type_name):
        return ast.literal_eval(source.split(f'let {name} : {type_name} := #', 1)[1].split(']', 1)[0] + ']')
    assert targets == literal('targets', 'Array Nat')
    assert [(c, d) for c, d, _ in ranks] == literal('pools', 'Array (Nat × Nat)')
    base = parent_pool()
    for name, value in [('guard', base[32]), ('anchor', base[3] & base[15])]:
        assert int(source.split(f'let {name} : Nat := ', 1)[1].splitlines()[0], 16) == value
    point, partner = sorted((wire, 19))
    mask = 1 if point == 19 else 2
    eligible = [supply_test([rank], partner, point, mask) for rank in ranks]
    choices = [{j for j, test in enumerate(eligible) if test(t)} for t in targets]
    assert all(choices)
    needed = minimum_cover(map(frozenset, choices))
    if wire == 18:
        assert len(needed) == len(ranks)
    else:
        deletions = [j for j in range(len(ranks)) if all(row - {j} for row in choices)]
        assert len(needed) == 19
        expected_deletions = {20: [16], 24: [17, 19]}
        assert deletions == expected_deletions[wire]
        if wire == 24:
            assert all(row - set(deletions) for row in choices)
        print('zero-based individually dispensable pool indices', deletions)
    print('products / necessary pools / minimum replayed OR floor', len(targets), len(needed),
          min(k for _, _, k in ranks))
    print('products served by just one pool', sum(len(c) == 1 for c in choices))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--wire', type=int, choices=(18, 20, 24), default=18)
    replay(parser.parse_args().wire)
