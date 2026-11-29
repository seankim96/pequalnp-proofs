"""Certify the exact menu size when either AND or OR may observe the selected pair."""
import argparse
from collections import defaultdict, deque
import gzip
from itertools import combinations_with_replacement
import json
from pathlib import Path

from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

from order3_case35_h19_masked_point_pairs import prefix_sources
from order3_case35_h19_zero_twelve_certificates import maximal


def observations():
    wires = prefix_sources()
    table = {}
    for i, j in combinations_with_replacement(range(len(wires)), 2):
        for mask in range(4):
            a = wires[i] & wires[32] if mask & 1 else wires[i]
            b = wires[j] & wires[32] if mask & 2 else wires[j]
            table[i, j, mask] = (a & b, a | b)
    return table


def construct(table):
    # A maximal column can only be covered by the identical column, for that operation.
    banks = [dict() for _ in range(2)]
    for layout, pair in table.items():
        for op in range(2):
            banks[op].setdefault(pair[op], layout)
    tops = [sorted(maximal(set(bank))) for bank in banks]
    index = [{w: k for k, w in enumerate(side)} for side in tops]
    edges = {}
    neighbors = defaultdict(set)
    for layout, (a, b) in table.items():
        if a in index[0] and b in index[1]:
            left, right = index[0][a], index[1][b]
            edges.setdefault((left, right), layout)
            neighbors[left].add(right)
    rows, cols = zip(*edges)
    graph = csr_matrix(([1] * len(edges), (rows, cols)), shape=tuple(map(len, tops)))
    mates = maximum_bipartite_matching(graph, perm_type='column').tolist()
    inverse = {v: u for u, v in enumerate(mates) if v >= 0}
    menu = {edges[u, v] if v >= 0 else banks[0][tops[0][u]] for u, v in enumerate(mates)}
    menu.update(banks[1][w] for v, w in enumerate(tops[1]) if v not in inverse)
    # Alternating reachability produces incompatible tagged obligations.
    left_seen = {u for u, v in enumerate(mates) if v < 0}
    queue = deque(left_seen)
    right_seen = set()
    while queue:
        u = queue.popleft()
        for v in neighbors[u]:
            if v == mates[u] or v in right_seen:
                continue
            right_seen.add(v)
            if v in inverse and inverse[v] not in left_seen:
                left_seen.add(inverse[v])
                queue.append(inverse[v])
    packing = [(0, *banks[0][tops[0][u]]) for u in sorted(left_seen)]
    packing += [(1, *banks[1][w]) for v, w in enumerate(tops[1]) if v not in right_seen]
    print("maximal AND / OR columns, matched pairs", *map(len, tops), len(inverse))
    return {"menu": sorted(menu), "packing": packing}


def check(table, record):
    # Independent of maximality, graph construction, and the matching algorithm.
    if not __debug__:
        raise RuntimeError("certificate replay requires Python assertions")
    negative = ((1 << 468) - 1) << 52
    def dominates(donor, candidate):
        return ((candidate ^ negative) & ~(donor ^ negative)) == 0

    menu = [tuple(x) for x in record["menu"]]
    assert len(menu) == len(set(menu))
    all_columns = [set(pair[k] for pair in table.values()) for k in range(2)]
    packed = [set(), set()]
    for k, *layout in record["packing"]:
        assert k in (0, 1)
        w = table[tuple(layout)][k]
        assert w not in packed[k]
        packed[k].add(w)
    count = sum(map(len, packed))
    assert count == len(menu)
    hits = [{}, {}]
    for k in range(2):
        donors = {table[p][k] for p in menu}
        for w in all_columns[k]:
            assert any(dominates(d, w) for d in donors)
            hits[k][w] = sum(dominates(w, t) for t in packed[k])
    assert all(hits[0][a] + hits[1][b] <= 1 for a, b in table.values())
    print("checked layouts, AND / OR signatures, menu upper bound, packing lower bound",
          len(table), *map(len, all_columns), len(menu), count)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["discover", "verify"])
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    table = observations()
    if args.mode == "discover":
        record = construct(table)
        check(table, record)
        data = json.dumps(record, separators=(",", ":")).encode()
        args.certificate.write_bytes(gzip.compress(data, mtime=0))
    else:
        check(table, json.loads(gzip.decompress(args.certificate.read_bytes())))
