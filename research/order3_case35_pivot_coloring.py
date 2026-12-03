"""Build and color the incompatibility graph certified by finite positive packings."""
from itertools import combinations

from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_initial_cover import FLAGS, cover_solver


def probe(bank, budget=17, node_limit=20000):
    positives = [transpose(bank, i) for i in range(52)]
    eligible = [r for r in range(468) if cover_solver(bank, r)(FLAGS) >= budget]
    graphs = {}
    unknown_singles = []
    for r in eligible:
        n = transpose(bank, 52 + r)
        adjacency = tuple(sum(1 << j for j, y in enumerate(positives)
                              if i != j and x & y & ~n == 0)
                          for i, x in enumerate(positives))
        status, _ = find_pack(adjacency, budget, node_limit)
        if status == "FOUND":
            graphs[r] = adjacency
        elif status == "UNKNOWN":
            unknown_singles.append(r)

    neighbors = {r: set() for r in graphs}
    edges = []
    unknown_pairs = []
    for i, j in combinations(graphs, 2):
        union = tuple(x | y for x, y in zip(graphs[i], graphs[j], strict=True))
        status, _ = find_pack(union, budget + 2, node_limit)
        if status == "FOUND":
            neighbors[i].add(j)
            neighbors[j].add(i)
            edges.append([i, j])
        elif status == "UNKNOWN":
            unknown_pairs.append([i, j])

    colors = {}
    while len(colors) < len(graphs):
        def priority(r):
            used = {colors[n] for n in neighbors[r] if n in colors}
            return len(used), len(neighbors[r]), -r

        r = max((n for n in graphs if n not in colors), key=priority)
        used = {colors[n] for n in neighbors[r] if n in colors}
        colors[r] = next(c for c in range(len(graphs) + 1) if c not in used)

    assert all(colors[i] != colors[j] for i, j in edges)
    return dict(eligible=eligible, vertices=list(graphs), edges=edges, color=colors,
                unknown_pairs=unknown_pairs, unknown_singles=unknown_singles)
