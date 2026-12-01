"""Exact size/weight profiles for exceptional port selections inducing maximum degree one."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from unittest.mock import patch

import order3_case35_star_preloads as preloads
from order3_case35_grouped_prefix_frontier import verify
from order3_case35_point_seven_probes import matching_weight


def profile(weights, adj):
    """For each size return the maximum sum, number attaining it, and a witness mask."""
    @lru_cache(None)
    def solve(live):
        if not live:
            return ((0, 1, 0),)
        bit = live & -live
        v = bit.bit_length() - 1
        remaining = live ^ bit
        answer = list(solve(remaining))
        isolated = remaining & ~adj[v]

        def include(mask, offset, cost, chosen):
            for k, (weight, count, witness) in enumerate(solve(mask), offset):
                proposed = (weight + cost, count, witness | chosen)
                if k == len(answer):
                    answer.append(proposed)
                elif proposed[0] > answer[k][0]:
                    answer[k] = proposed
                elif proposed[0] == answer[k][0]:
                    answer[k] = (proposed[0], answer[k][1] + count, min(answer[k][2], proposed[2]))

        include(isolated, 1, weights[v], bit)
        neighbors = adj[v] & remaining
        while neighbors:
            ubit = neighbors & -neighbors
            u = ubit.bit_length() - 1
            neighbors ^= ubit
            include(isolated & ~adj[u], 2, weights[v] + weights[u], bit | ubit)
        return tuple(answer)

    result = solve((1 << len(weights)) - 1)
    solve.cache_clear()
    return result


def enumerate_profile(weights, adj):
    """Independent enumeration in increasing vertex order, pruning forbidden triples."""
    answer = []
    def visit(start, selected, weight):
        size = selected.bit_count()
        if size == len(answer):
            answer.append((weight, 1, selected))
        elif weight > answer[size][0]:
            answer[size] = (weight, 1, selected)
        elif weight == answer[size][0]:
            answer[size] = (weight, answer[size][1] + 1, min(selected, answer[size][2]))
        for u in range(start, len(adj)):
            hits = adj[u] & selected
            if hits.bit_count() > 1 or (hits and adj[hits.bit_length()-1] & selected):
                continue
            visit(u+1, selected | (1 << u), weight + weights[u])
    visit(0, 0, 0)
    return tuple(answer)


def analyze(record):
    if record[3] is not None:
        raise ValueError('expected grouped certificate')
    # Observe the verified inputs and output of the unmodified integer checker.
    with patch.object(preloads, 'replay', wraps=preloads.replay) as observer:
        rank = verify(record)
    if observer.call_count != 1:
        raise ValueError('expected one probe replay')
    pool, cert = observer.call_args.args
    if observer.call_args.kwargs != {'unique_paid_outputs': True}:
        raise ValueError('expected unique paid outputs')
    rows = [j for j, _ in cert['packs']]
    k = len(rows)
    width = sum(len(flags) for _, flags in cert['packs'])
    ones = [sum(col >> (52+j) & 1 for j in rows) for col in pool]
    blocked = {i for i, _ in cert['constants']}
    ids = [i for i, count in enumerate(ones) if i not in blocked and max(count, k-count) <= 128]
    if len(cert['guard']) < 129:
        ids.extend([len(pool), len(pool)+1])
    weights = [min(128, ones[i] if i < len(pool) else ones[32]) for i in ids]
    adj = [0]*len(ids)
    for i,j,_ in cert['incompatible']:
        u,v = ids.index(i), ids.index(j)
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    table = profile(weights, adj)
    if table != enumerate_profile(weights, adj):
        raise ValueError('independent maximum weight, multiplicity or witness mismatch')
    root = matching_weight(k)
    free = matching_weight(k, True)
    old = 2*root - max(w for w, _, _ in table)
    if len(table) <= 3:
        old = max(old, 2*free)
    def floor(charge):
        return (width + charge + k - 1)//k - 1
    if floor(old) != rank[-1]:
        raise ValueError('original probe-floor mismatch')

    # At most two selected exceptions can always be put on opposite traces.
    # An affected trace keeps at least max(root - loss, free) paid true entries.
    cap = root - free
    clipped = profile([min(w, cap) for w in weights], adj)
    lower = min(2*root - (clipped[m][0] if m <= 2 else row[0])
                for m,row in enumerate(table))
    assert lower >= old
    return dict(ports=ids, weights=weights, neighbors=adj, profile=table, rows=k, width=width,
                root=root, free=free, original_charge=old, refined_charge=lower,
                original_floor=floor(old), refined_floor=floor(lower))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger', type=Path)
    parser.add_argument('digest')
    parser.add_argument('archive', type=Path)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    raw = gzip.decompress(args.ledger.read_bytes())
    if sha256(raw).hexdigest() != args.digest:
        raise ValueError('wrong ledger')
    records = list(map(json.loads, raw.splitlines()))
    with ProcessPoolExecutor(max_workers=3) as workers:
        out = list(workers.map(analyze, records))
    data = json.dumps(out, separators=(',', ':')).encode()
    if args.replay:
        if gzip.decompress(args.archive.read_bytes()) != data:
            raise ValueError('replay mismatch')
    else:
        args.archive.write_bytes(gzip.compress(data, mtime=0))
    for i,row in enumerate(out,1):
        print(i, len(row['ports']), len(row['profile'])-1, row['original_charge'], row['refined_charge'],
              row['original_floor'], row['refined_floor'])
