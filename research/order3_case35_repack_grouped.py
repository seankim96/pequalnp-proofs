"""Try exact maximum-width packings at selected cardinalities and replay the circuit floor."""
import argparse
import gzip
from functools import partial
from hashlib import sha256
import json
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor

from order3_case35_dominated_rows import graph
from order3_case35_packing_capacity import BASE, POS, check_record, packing, prune_sources, width_profile


def strengthen(item, compute_profile=None):
    line, record = item
    if record[3] is not None:
        raise ValueError('expected a grouped certificate')
    a, b = (int(x, 16) for x in record[:2])
    sources = prune_sources([*BASE, a, b])
    flags, weights, _ = graph(record)
    profile = (compute_profile or width_profile)(flags, weights)
    old_rows = len(record[2]['packs'])
    tried = []
    for k in dict.fromkeys([129, old_rows, len(profile) - 1]):
        if k < 129 or k >= len(profile):
            continue
        width, rows = profile[k]
        tests = []
        for row in rows:
            groups = {s & POS for s in sources if not (s >> (52 + row)) & 1 and (s & POS).bit_count() > 1}
            tests.append([row, packing(tuple(sorted(groups)))])
        assert sum(len(p) for _, p in tests) == width
        cert = dict(record[2], packs=tests)
        try:
            _, _, floor = check_record((a, b, cert, None))
        except ValueError as error:
            if str(error) != 'two preloaded columns could still fit nineteen ORs':
                raise
            floor = None
        tried.append([k, width, floor])
        if floor is not None and floor > record[-1]:
            return line, tried, [*record[:2], cert, None, floor]
    return line, tried, None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger', type=Path)
    parser.add_argument('digest')
    parser.add_argument('archive', type=Path)
    parser.add_argument('--lines', type=int, nargs='+', required=True)
    parser.add_argument('--split-components', action='store_true',
                        help='split disconnected subproblems and branch on a maximum-degree vertex')
    args = parser.parse_args()
    search = strengthen
    if args.split_components:
        from order3_case35_component_width import width_profile as split_profile
        search = partial(strengthen, compute_profile=split_profile)
    raw = gzip.decompress(args.ledger.read_bytes())
    if sha256(raw).hexdigest() != args.digest:
        raise ValueError('input digest changed')
    records = list(map(json.loads, raw.splitlines()))
    with ProcessPoolExecutor(max_workers=3) as workers:
        improvements = []
        for line, tried, result in workers.map(search, [(i, records[i-1]) for i in args.lines]):
            print('line / [rows, width, verified floor] / improved', line, tried, bool(result), flush=True)
            if result:
                improvements.append(json.dumps(result, separators=(',', ':'))+'\n')
    args.archive.write_bytes(gzip.compress(''.join(improvements).encode(), mtime=0))
