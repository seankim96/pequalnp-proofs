"""Find checked integer witnesses for hard products using weighted negative cliques."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import gzip
from itertools import combinations
import json
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix, vstack

from order3_case35_colored_trace import family, witness_graph
from order3_case35_h19_and_or_and import check_record, repeated_weight
from order3_case35_h19_exceptional_floor import pairings
from order3_case35_h19_operand_traces import min_or_weight
from order3_case35_h19_zero_twelve_certificates import BASE, POS, envelope, independent, packing, prune_sources


def fixed_port_certificate(pool, graph):
    count = len(pool)
    ports = range(count + 2)
    columns = [w >> 52 for w in [*pool, pool[32], pool[32]]]

    @lru_cache(None)
    def fixed(indices, minimum):
        groups = [(1 << 468) - 1]
        for t in indices:
            possible = []
            for mask in groups:
                possible.append(mask & ~columns[t])
                if t < count:
                    possible.append(mask & columns[t])
            groups = [mask for mask in possible if mask.bit_count() >= minimum]
        for mask in sorted(groups, key=int.bit_count, reverse=True):
            witness = family(graph, [j for j in range(468) if mask >> j & 1], minimum)
            if witness:
                return witness
        return []

    blocked = [fixed((i,), 65) for i in range(count)]
    if not all(blocked):
        return None
    edges = {pair: rows for pair in combinations(ports, 2) if (rows := fixed(pair, 65))}
    fibers = {}

    def extend(chosen, start):
        if len(chosen) < 5:
            for t in range(start, count + 2):
                more = chosen + (t,)
                if all(sum(tuple(sorted((a, b))) in edges for b in more if b != a) <= 1 for a in more):
                    if not extend(more, t + 1):
                        return False
            return True
        for blocks in pairings(chosen):
            def separate(s):
                return all(len(set(block).intersection(s)) <= 1 for block in blocks)
            if any(pair in edges and separate(pair) for pair in combinations(chosen, 2)):
                continue
            subsets = [s for k in range(3, 6) for s in combinations(chosen, k) if separate(s)]
            if any(s in fibers for s in subsets):
                continue
            for s in subsets:
                rows = fixed(s, 2 ** (8 - len(s)) + 1)
                if rows:
                    fibers[s] = rows
                    break
            else:
                return False
        return True

    if not extend((), 0):
        return None
    return [[i, j, rows] for (i, j), rows in edges.items()], [list(fibers.items()), blocked, 4]


def discover_weighted(product):
    a, d = envelope(BASE[3] & BASE[15]), envelope(product)
    pool = prune_sources([*BASE, a, d])
    graph = witness_graph(pool)
    guard_off = independent(graph, [j for j in range(468) if not BASE[32] >> (52 + j) & 1])
    flags = [packing(tuple(sorted({w & POS for w in pool if not w >> (52 + j) & 1
                                   and (w & POS).bit_count() > 1}))) for j in range(468)]
    weights = np.array(list(map(len, flags)))
    u, v = np.where(np.triu(graph == 0, k=1))
    n = len(u)
    incidence = coo_matrix((np.ones(2 * n), (np.repeat(np.arange(n), 2),
                            np.column_stack((u, v)).ravel())), shape=(n, 468))
    matrix = vstack((incidence, np.ones((1, 468))), format="csc")
    outcomes = []

    def optimize(lo, hi, offset):
        constraints = LinearConstraint(matrix, np.r_[np.full(n, -np.inf), lo], np.r_[np.ones(n), hi])
        res = milp(-(weights + offset), integrality=np.ones(468), bounds=Bounds(0, 1),
                   constraints=constraints, options={"time_limit": 12, "threads": 1})
        outcomes.append((lo, offset, int(res.status)))
        return [] if res.x is None else list(map(int, np.flatnonzero(res.x > 0.5)))

    def record(rows, edges=None, extra=None):
        cert = dict(packs=[[j, flags[j]] for j in rows], guard=guard_off)
        if edges is not None:
            cert.update(incompatible=edges, constants=[])
        try:
            k = check_record((a, d, cert, extra))[-1]
        except ValueError:
            return None
        return [hex(a), hex(d), cert, extra, k]

    for offset in (-8, 0, 4):
        rows = optimize(129, np.inf, offset)
        if rows and (witness := record(rows)):
            return witness, outcomes

    def short_floor(rows):
        k = len(rows)
        if not 97 <= k <= 128:
            return 0
        trace = min(2 * repeated_weight(k), 2 * min_or_weight(k, 2))
        return (sum(weights[j] for j in rows) + trace + k - 1) // k - 1

    rows = independent(graph, list(range(468)))
    for offset in (-14, -10, -8, 0):
        if short_floor(rows) > 19:
            break
        candidate = optimize(97, 128, offset)
        if short_floor(candidate) > short_floor(rows):
            rows = candidate
    if short_floor(rows) > 19 and (evidence := fixed_port_certificate(pool, graph)):
        return record(rows, *evidence), outcomes
    return None, outcomes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frontier", type=Path, help="gzipped independent/dependent frontier")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    sets = json.loads(gzip.decompress(args.frontier.read_bytes()))
    products = sorted({int(v, 16) for group in sets.values() for v in group})
    results = []
    with ProcessPoolExecutor(max_workers=4) as workers:
        for product, (record, outcomes) in zip(products, workers.map(discover_weighted, products)):
            print(hex(product), "MILP statuses", outcomes, "verified OR floor", record[-1] if record else None)
            if record:
                results.append(record)
    args.output.write_bytes(gzip.compress(json.dumps(results, separators=(",", ":")).encode(), mtime=0))
