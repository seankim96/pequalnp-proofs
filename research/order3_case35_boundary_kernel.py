"""Preserve packing sizes and widths conditional on the exact chosen boundary rows."""
import argparse
import gzip
import json
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from order3_case35_dominated_rows import graph
from order3_case35_join_spectrum import components, local_solver


def component_table(rows, boundary, weights, adj):
    # Each feasible boundary trace restricts all possible interior witnesses.
    table = {}
    for size in range(len(boundary) + 1):
        for trace in combinations(boundary, size):
            if any(not (adj[u] >> v) & 1 for u, v in combinations(trace, 2)):
                continue
            available = [u for u in rows if all((adj[u] >> v) & 1 for v in trace)]
            table[trace] = local_solver(available, weights, adj)[0]
    return table


def reduce_component(group, weights, adj, saved):
    def conflicts(row):
        return sum(v != row and not (adj[row] >> v) & 1 for v in group)

    order = sorted(group, key=lambda row: (-conflicts(row), row))
    boundary = order[:2]
    interior = order[2:]
    target = component_table(interior, boundary, weights, adj)
    if saved is None:
        kept = list(interior)
        for row in interior:
            trial = [v for v in kept if v != row]
            if component_table(trial, boundary, weights, adj) == target:
                kept = trial
    else:
        kept = saved['kept']
    if len(kept) != len(set(kept)) or not set(kept) <= set(interior):
        raise ValueError('invalid interior rows')
    if component_table(kept, boundary, weights, adj) != target:
        raise ValueError('changed conditional spectrum')
    for row in kept:
        if component_table([v for v in kept if v != row], boundary, weights, adj) == target:
            raise ValueError('redundant interior row')
    return dict(boundary=boundary, kept=kept, profiles=[
        [list(trace), list(map(hex, profile))] for trace, profile in target.items()
    ])


def analyze(record, saved):
    _, weights, adj = graph(record)
    groups = components(range(len(weights)), adj)
    parts = [reduce_component(group, weights, adj, saved[i] if saved is not None else None)
             for i, group in enumerate(groups)]
    boundary_count = sum(len(p['boundary']) for p in parts)
    kept_count = sum(len(p['kept']) for p in parts)
    # Across components all pairs are compatible. Every combination of their traces occurs.
    trace_count = 1
    for part in parts:
        trace_count *= len(part['profiles'])
    print('input / fixed boundary / retained interior / deleted / distinct joint traces',
          len(weights), boundary_count, kept_count, len(weights)-boundary_count-kept_count,
          trace_count, flush=True)
    return parts


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger', type=Path)
    parser.add_argument('digest')
    parser.add_argument('archive', type=Path)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    raw = gzip.decompress(args.ledger.read_bytes())
    if sha256(raw).hexdigest() != args.digest:
        raise ValueError('wrong input ledger')
    records = list(map(json.loads, raw.splitlines()))
    lines = [min((i for i, r in enumerate(records) if r[-1] == floor),
                 key=lambda i: len(records[i][2]['packs'])) for floor in sorted({r[-1] for r in records})]
    prior = json.loads(gzip.decompress(args.archive.read_bytes())) if args.replay else {}
    result = {}
    for line in lines:
        key = str(line + 1)
        print('ledger line / floor', key, records[line][-1], flush=True)
        result[key] = analyze(records[line], prior[key] if args.replay else None)
    if args.replay:
        if result != prior:
            raise ValueError('replayed archive differs')
    else:
        args.archive.write_bytes(gzip.compress(json.dumps(result, separators=(',', ':')).encode(), mtime=0))
