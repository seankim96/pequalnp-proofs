"""Delete rows while preserving every attainable clique size and weight per conflict component."""
import argparse
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from pathlib import Path

from order3_case35_dominated_rows import graph
from order3_case35_join_spectrum import components, local_solver, spectrum, values


def component_kernel(group, weights, adj):
    bad = [sum(1 << j for j, b in enumerate(group) if a != b and not (adj[a] >> b) & 1)
           for a in group]

    @lru_cache(None)
    def table(mask):
        if not mask:
            return (1,)
        bit = mask & -mask
        i = bit.bit_length() - 1
        rest = mask ^ bit
        return merged(table(rest), table(rest & ~bad[i]), weights[group[i]])

    live = (1 << len(group)) - 1
    for i in sorted(range(len(group)), key=lambda j: (-bad[j].bit_count(), group[j])):
        rest = live ^ (1 << i)
        omit = table(rest)
        take = table(rest & ~bad[i])
        if all(k + 1 < len(omit) and not ((b << weights[group[i]]) & ~omit[k + 1])
               for k, b in enumerate(take)):
            live = rest
    survivors = [group[i] for i in values(live)]
    table.cache_clear()
    return survivors


def merged(omit, take, weight):
    out = list(omit)
    for k, b in enumerate(take, 1):
        if k == len(out):
            out.append(0)
        out[k] |= b << weight
    return tuple(out)


def audit(group, kept, weights, adj):
    # Check the final induced subgraph directly, independently of every greedy decision.
    original = local_solver(group, weights, adj)[0]
    result = local_solver(kept, weights, adj)[0]
    if result != original:
        raise ValueError('component spectrum changed')
    essential = []
    for v in kept:
        smaller = local_solver([u for u in kept if u != v], weights, adj)[0]
        for k, b in enumerate(result):
            missing = b & ~(smaller[k] if k < len(smaller) else 0)
            if missing:
                essential.append([v, k, missing.bit_length() - 1])
                break
        else:
            raise ValueError('retained row has no local essentiality witness')
    return essential


def run(record, old):
    _, weights, adj = graph(record)
    parts = components(range(len(weights)), adj)
    retained = []
    details = []
    if old is not None and len(old['components']) != len(parts):
        raise ValueError('component count')
    for i, group in enumerate(parts):
        kept = component_kernel(group, weights, adj) if old is None else old['components'][i]['kept']
        if len(set(kept)) != len(kept) or not set(kept) <= set(group):
            raise ValueError('invalid retained vertices')
        witnesses = audit(group, kept, weights, adj)
        retained.extend(kept)
        details.append(dict(kept=kept, essential=witnesses))
    before = spectrum(range(len(weights)), weights, adj)[0]
    after, trace = spectrum(retained, weights, adj)
    if before != after:
        raise ValueError('global exact spectrum changed')
    k = len(after) - 1
    feasible = list(values(after[k]))
    witnesses = [trace(k, z) for z in feasible]
    for z, rows in zip(feasible, witnesses):
        if (len(rows) != len(set(rows)) or len(rows) != k or not set(rows) <= set(retained)
                or sum(weights[x] for x in rows) != z
                or any(not (adj[x] >> y) & 1 for j, x in enumerate(rows) for y in rows[:j])):
            raise ValueError('invalid maximum-cardinality witness')
    data = dict(preloads=record[:2], components=details, capacity=k,
                capacity_witnesses=list(zip(feasible, witnesses)), spectrum=list(map(hex, after)))
    print('original / retained / local-essential / exact pairs / capacity / capacity widths',
          len(weights), len(retained), sum(len(c['essential']) for c in details),
          sum(b.bit_count() for b in after), k, len(feasible), flush=True)
    return data


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('ledger', type=Path)
    ap.add_argument('digest')
    ap.add_argument('archive', type=Path)
    ap.add_argument('--lines', type=int, nargs='+', required=True)
    ap.add_argument('--replay', action='store_true')
    args = ap.parse_args()
    raw = gzip.decompress(args.ledger.read_bytes())
    if sha256(raw).hexdigest() != args.digest:
        raise ValueError('ledger hash')
    records = list(map(json.loads, raw.splitlines()))
    prior = json.loads(gzip.decompress(args.archive.read_bytes())) if args.replay else {}
    data = {}
    for line in args.lines:
        if not 1 <= line <= len(records):
            raise ValueError('line index')
        data[str(line)] = run(records[line - 1], prior[str(line)] if args.replay else None)
    encoded = json.dumps(data, separators=(',',':')).encode()
    if args.replay:
        if json.loads(encoded) != prior:
            raise ValueError('replayed archive differs')
    else:
        args.archive.write_bytes(gzip.compress(encoded, mtime=0))
