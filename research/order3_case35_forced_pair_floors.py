"""Conditional suffix OR floors by the number of selected incompatibility edges."""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_paired_port_profile import analyze


def spectrum(weights, neighbors):
    @lru_cache(None)
    def solve(live):
        if not live:
            return {(0, 0): 0}
        bit = live & -live
        v = bit.bit_length() - 1
        rest = live ^ bit
        answer = dict(solve(rest))

        def include(tail, vertices, edges, extra):
            for (n, m), weight in solve(tail).items():
                key = (n + vertices, m + edges)
                answer[key] = max(answer.get(key, 0), weight + extra)

        isolated = rest & ~neighbors[v]
        include(isolated, 1, 0, weights[v])
        partners = rest & neighbors[v]
        while partners:
            other = partners & -partners
            partners ^= other
            u = other.bit_length() - 1
            include(isolated & ~neighbors[u], 2, 1, weights[v] + weights[u])
        return answer

    result = solve((1 << len(weights)) - 1)
    solve.cache_clear()
    return result


def audit(row):
    adj = row['neighbors']
    weights = row['weights']
    table = spectrum(weights, adj)
    independently = {}
    # Every selection that could evade floor 21 contributes its exact edge set.
    # Retain only inclusion-minimal sets after enumeration.
    weak = set()

    def visit(start, chosen, color, edges, loss):
        key = (chosen.bit_count(), edges)
        charge = 2 * row['root'] - loss
        if key[0] <= 2:
            charge = max(charge, 2 * row['free'])
        if (row['width'] + charge - 1) // row['rows'] < 21:
            edge_set = []
            for v in range(len(adj)):
                if color >> v & 1:
                    lower = adj[v] & chosen & ((1 << v) - 1)
                    if lower.bit_count() != 1:
                        raise ValueError('not the canonical orientation')
                    edge_set.append((row['ports'][lower.bit_length()-1], row['ports'][v]))
            weak.add(frozenset(edge_set))
        independently[key] = max(independently.get(key, 0), loss)
        for v in range(start, len(adj)):
            hits = chosen & adj[v]
            if hits.bit_count() > 1:
                continue
            if hits:
                u = hits.bit_length() - 1
                if chosen & adj[u]:
                    continue
            # The larger endpoint is on the true side of the canonical orientation.
            next_color = color | (1 << v) if hits else color
            assert next_color.bit_count() == edges + bool(hits)
            visit(v + 1, chosen | (1 << v), next_color, edges + bool(hits), loss + weights[v])

    visit(0, 0, 0, 0, 0)
    if table != independently:
        raise ValueError('edge-indexed maxima differ')
    for n, (weight, _, _) in enumerate(row['profile']):
        if max(w for (k, _), w in table.items() if k == n) != weight:
            raise ValueError('size profile mismatch')
    floors = []
    for budget in range(max(m for _, m in table) + 1):
        feasible = [(k, w) for (k, m), w in table.items() if m <= budget]
        charge = 2 * row['root'] - max(w for _, w in feasible)
        if max(k for k, _ in feasible) <= 2:
            charge = max(charge, 2 * row['free'])
        floors.append((row['width'] + charge - 1) // row['rows'])
    if floors[-1] != row['original_floor']:
        raise ValueError('full floor changed')
    alternatives = sorted(sorted(s) for s in weak if not any(t < s for t in weak))
    return dict(weak_edge_alternatives=alternatives, table=[[k,m,w] for (k,m),w in sorted(table.items())], floors=floors)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('ledger', type=Path)
    p.add_argument('digest')
    p.add_argument('archive', type=Path)
    p.add_argument('--replay', action='store_true')
    args = p.parse_args()
    raw = gzip.decompress(args.ledger.read_bytes())
    if sha256(raw).hexdigest() != args.digest:
        raise ValueError('ledger digest mismatch')
    out = [audit(analyze(json.loads(line))) for line in raw.splitlines()]
    data = json.dumps(out, separators=(',', ':')).encode()
    if args.replay:
        if gzip.decompress(args.archive.read_bytes()) != data:
            raise ValueError('archive mismatch')
    else:
        args.archive.write_bytes(gzip.compress(data, mtime=0))
    print('conditional floors (zero to all forced pairs)', sorted(Counter(tuple(r['floors']) for r in out).items()))
