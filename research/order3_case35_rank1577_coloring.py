"""Probe the near-tight coloring obstruction on the surviving rank-1577 third OR."""
from itertools import combinations
import json

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_rank3_third_or import unions


def probe():
    b = tuple(parent_pool())
    base = (*b, b[28] | b[34])
    seconds = unions(set(base) | {w & b[32] for w in base})
    bank = (*base, seconds[1577])
    bank = (*bank, unions(canonical_terms(bank)[1])[2520])
    rows = [transpose(bank, i) for i in range(520)]
    size, budget = 17, 5000
    def witness(pivots, target):
        adj = [0] * 52
        for i, j in combinations(range(52), 2):
            if any((rows[i] & rows[j]) & ~rows[52+n] == 0 for n in pivots):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        status, flags = find_pack(adj, target, budget)
        if flags:
            assert len(set(flags)) == target
            assert all(any(rows[i] & rows[j] & ~rows[52+n] == 0 for n in pivots)
                       for i, j in combinations(flags, 2))
        return status, flags
    candidates = [n for n in range(468) if cover_solver(bank, n)(FLAGS) >= size]
    singles = {n:witness([n], size) for n in candidates}
    vertices = [n for n, (_, flags) in singles.items() if flags]
    pairs = [[a,b,*witness([a,b],size+2)] for a,b in combinations(vertices,2)]
    edges = {(a,b) for a,b,_,flags in pairs if flags}
    colors = {}
    for v in sorted(vertices, key=lambda n: -sum(n in e for e in edges)):
        used = {c for u,c in colors.items() if tuple(sorted((u,v))) in edges}
        colors[v] = next(c for c in range(len(vertices)+1) if c not in used)
    assert all(colors[u] != colors[v] for u,v in edges)
    return dict(path=[1577,2520],remaining_ors=size,nodes_per_pack=budget,
                qualifying_by_cover=len(candidates),singles=singles,
                pairs=pairs,certified_edges=len(edges),coloring=colors,
                used_colors=len(set(colors.values())))

if __name__ == '__main__':
    print(json.dumps(probe(),separators=(',',':')))
