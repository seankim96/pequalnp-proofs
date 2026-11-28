"""Check clique and coloring bounds for the two fixed AND receivers of OR(3,12)."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from random import Random
from pathlib import Path

import numpy as np
from order3_case35_h19_masked_point_pairs import dominates, prefix_sources
from order3_case35_h19_zero_twelve_certificates import BASE, ROOT, witness_graph

SIZE = 468
ALL = (1 << SIZE) - 1
PREFIX = prefix_sources() + [BASE[3] | BASE[12]]
PARENT = ROOT / "case35-h19-3-12-post-eight-twelve-50.json.gz"
DIGEST = "63fa112288b182c213dea21c65031ffb6b1d761260ab1a3df01bc44a786dc7eb"


def layouts():
    data = gzip.decompress(PARENT.read_bytes())
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("unexpected inherited frontier")
    wanted = {int(w, 16) for w in json.loads(data)["independent"]}
    physical = {}
    for i, j in combinations_with_replacement(range(len(PREFIX)), 2):
        physical.setdefault(PREFIX[i] | PREFIX[j], (i, j))
    for y, z in combinations_with_replacement(physical, 2):
        p = y & z
        if p in wanted and not any(dominates(v, p) for v in (y, z, y & BASE[32], z & BASE[32])):
            yield (*physical[y], *physical[z])


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def remove_resolved(graph, x, y):
    x, y = x >> 52, y >> 52
    return [neighbors & ~((ALL ^ x if x >> j & 1 else x) &
                          (ALL ^ y if y >> j & 1 else y)) for j, neighbors in enumerate(graph)]


def starting_graph(independent_check):
    fast = witness_graph(BASE) != 0
    np.fill_diagonal(fast, False)
    graph = [int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little") for row in fast]
    if independent_check:
        # For a fixed positive p and first negative j, every source true at
        # p but false at j must be true at the second negative. A guard on
        # at p must also be on at both negatives.
        direct = [0] * SIZE
        guard = BASE[32] >> 52
        for p in range(52):
            required = [v >> 52 for v in BASE if v >> p & 1]
            eligible = guard if BASE[32] >> p & 1 else ALL
            for j in members(eligible):
                partners = eligible
                for v in required:
                    if not v >> j & 1:
                        partners &= v
                direct[j] |= partners & ~(1 << j)
        if direct != graph:
            raise ValueError("positive-witness edge graphs disagree")
    return remove_resolved(graph, BASE[3], BASE[15])


def candidates(graph):
    order = sorted(range(SIZE), key=lambda v: -graph[v].bit_count())
    colors = []
    for v in order:
        for i, group in enumerate(colors):
            if not graph[v] & group:
                colors[i] |= 1 << v
                break
        else:
            colors.append(1 << v)
    clique = 0
    live = ALL
    while live:
        v = max(members(live), key=lambda i: (graph[i] & live).bit_count())
        clique |= 1 << v
        live &= graph[v]
    return clique, colors


def sharpen(graph, clique, classes):
    # Only ambiguous bit widths need further search. Alternate randomized
    # tie-breaking in the clique heuristic with saturation-degree coloring.
    def resolved():
        return (clique.bit_count() - 1).bit_length() == (len(classes) - 1).bit_length()

    if resolved():
        return clique, classes
    neighbors = [list(members(row)) for row in graph]
    for seed in range(12):
        rng = Random(seed)
        order = list(range(SIZE))
        rng.shuffle(order)
        priority = {v: k for k, v in enumerate(order)}
        live = ALL
        candidate = 0
        while live:
            v = max(members(live), key=lambda i: ((graph[i] & live).bit_count(), priority[i]))
            candidate |= 1 << v
            live &= graph[v]
        if candidate.bit_count() > clique.bit_count():
            clique = candidate
        if resolved():
            break
        saturation = [0] * SIZE
        uncolored = set(range(SIZE))
        groups = []
        while uncolored:
            v = max(uncolored, key=lambda i: (saturation[i].bit_count(), len(neighbors[i]), priority[i]))
            bit = (saturation[v] + 1) & ~saturation[v]
            idx = bit.bit_length() - 1
            if idx == len(groups):
                groups.append(0)
            groups[idx] |= 1 << v
            uncolored.remove(v)
            for j in neighbors[v]:
                saturation[j] |= bit
        if len(groups) < len(classes):
            classes = groups
        if resolved():
            break
    return clique, classes


def check(graph, clique, colors):
    if clique <= 0 or clique & ~ALL:
        raise ValueError("invalid clique")
    for v in members(clique):
        if (clique ^ (1 << v)) & ~graph[v]:
            raise ValueError("missing clique edge")
    union = 0
    for group in colors:
        if not group or group & ~ALL or group & union:
            raise ValueError("invalid color class")
        if any(graph[v] & group for v in members(group)):
            raise ValueError("adjacent rows share a color")
        union |= group
    if union != ALL:
        raise ValueError("uncolored row")
    return clique.bit_count(), len(colors)


def run(mode, path):
    start = starting_graph(independent_check=mode == "verify")
    rows = list(layouts())
    saved = {} if mode == "discover" else json.loads(gzip.decompress(path.read_bytes()))
    keys = {",".join(map(str, r)) for r in rows}
    if mode == "verify" and saved.keys() != keys:
        raise ValueError("ledger does not cover the canonical layouts")
    bounds = Counter()
    exact = 0
    numbers = []
    for r in rows:
        a, b, c, d = r
        graph = remove_resolved(start, PREFIX[a] | PREFIX[b], PREFIX[c] | PREFIX[d])
        key = ",".join(map(str, r))
        if mode == "discover":
            clique, colors = sharpen(graph, *candidates(graph))
            saved[key] = [hex(clique), [hex(v) for v in colors]]
        else:
            cl, cols = saved[key]
            clique, colors = int(cl, 16), [int(v, 16) for v in cols]
        lower, upper = check(graph, clique, colors)
        bounds[(lower - 1).bit_length(), (upper - 1).bit_length()] += 1
        exact += lower == upper
        numbers.append((lower, upper))
    if mode == "discover":
        path.write_bytes(gzip.compress(json.dumps(saved, separators=(",", ":")).encode(), mtime=0))
    print("canonical layouts", len(rows), "exact chromatic numbers", exact)
    print("minimum bits brackets", sorted(bounds.items()))
    print("clique range", min(i for i, _ in numbers), max(i for i, _ in numbers),
          "color count range", min(j for _, j in numbers), max(j for _, j in numbers))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["discover", "verify"])
    parser.add_argument("ledger", type=Path)
    args = parser.parse_args()
    run(args.mode, args.ledger)
