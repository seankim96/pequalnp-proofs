"""Fold incompatible dominated rows, retaining the optimum at each clique size."""
import argparse
import gzip
import json
from pathlib import Path

from order3_case35_packing_capacity import BASE, POS, packing, prune_sources, width_profile, witness_graph


def graph(record):
    pool = prune_sources([*BASE, *(int(s, 16) for s in record[:2])])
    flags = witness_graph(pool)
    weights = [len(packing(tuple(sorted({v & POS for v in pool
                       if not v >> (52+j) & 1 and (v & POS).bit_count() > 1})))) for j in range(468)]
    neighbors = [sum(1 << j for j in range(468) if i != j and flags[i,j]) for i in range(468)]
    if not (flags == flags.T).all():
        raise ValueError('packing graph must be symmetric')
    return flags, weights, neighbors


def eligible(u, v, live, weights, neighbors):
    return (u != v and live >> u & 1 and live >> v & 1 and weights[u] <= weights[v]
            and not neighbors[u] >> v & 1 and not (neighbors[u] & live & ~neighbors[v]))


def discover(weights, neighbors):
    live = (1 << len(weights)) - 1
    steps = []
    candidates = sorted(range(len(weights)), key=lambda i: (weights[i], i))
    while True:
        before = live
        for u in candidates:
            if live >> u & 1:
                v = next((i for i in reversed(candidates) if eligible(u, i, live, weights, neighbors)), None)
                if v is not None:
                    steps.append([u, v])
                    live ^= 1 << u
        if live == before:
            return steps


def run(ledger, archive, replay):
    records = [json.loads(line) for line in gzip.open(ledger, 'rt')]
    data = json.load(gzip.open(archive, 'rt')) if replay else []
    if replay and len(data) != len(records):
        raise ValueError('wrong pool count')
    for i, record in enumerate(records):
        flags, weights, neighbors = graph(record)
        steps = data[i]['steps'] if replay else discover(weights, neighbors)
        live = (1 << len(weights)) - 1
        for u, v in steps:
            if not eligible(u, v, live, weights, neighbors):
                raise ValueError('invalid domination step')
            live ^= 1 << u
        ids = [v for v in range(len(weights)) if live >> v & 1]
        reduced = width_profile(flags[ids][:,ids], [weights[v] for v in ids])
        # Cross-check against the independent recurrence on the original graph.
        original = width_profile(flags, weights)
        totals = [a for a, _ in reduced]
        if totals != [a for a, _ in original]:
            raise ValueError('cardinality profile changed')
        for k, (value, rows) in enumerate(reduced):
            witness = [ids[j] for j in rows]
            if (len(set(witness)) != k or len(witness) != k or sum(weights[j] for j in witness) != value
                    or any(not flags[u,v] for j,u in enumerate(witness) for v in witness[:j])):
                raise ValueError('lifted witness failed on original graph')
        result = dict(preloads=record[:2], steps=steps, widths=totals)
        if replay:
            if result != data[i]:
                raise ValueError('archived profile changed')
        else:
            data.append(result)
        print('pool / removed / retained / largest clique / widths matched', i+1, len(steps),
              len(ids), len(reduced)-1, len(totals), flush=True)
    if not replay:
        archive.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger', type=Path)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    run(args.ledger, args.archive, args.replay)
