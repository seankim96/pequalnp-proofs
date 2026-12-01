"""Build and replay threshold color certificates for negative-row packing widths."""
import argparse
from functools import lru_cache
import gzip
import json
from pathlib import Path

from scipy.sparse.csgraph import connected_components
from order3_case35_packing_capacity import BASE, POS, check, packing, prune_sources, width_profile, witness_graph


def maximal_cliques(vertices, edges):
    # Bron–Kerbosch, including the empty clique when no partner is available.
    def visit(chosen, possible, excluded):
        if not possible and not excluded:
            yield chosen
            return
        pivot = max(possible | excluded, key=lambda v: (len(possible & edges[v]), -v))
        for v in sorted(possible - edges[pivot]):
            yield from visit(chosen | {v}, possible & edges[v], excluded & edges[v])
            possible.remove(v)
            excluded.add(v)
    yield from visit(set(), set(vertices), set())


def partition(flags, widths, threshold):
    count, ids = connected_components(flags == 0)
    colors = [[v] for v, width in enumerate(widths) if width <= threshold]
    for component in range(count):
        active = {v for v, c in enumerate(ids) if c == component and widths[v] > threshold}
        edges = {v: {u for u in active if u != v and not flags[u, v]} for v in active}

        @lru_cache(None)
        def solve(vertices):
            if not vertices:
                return 0, ()
            v = max(vertices, key=lambda u: (widths[u], -u))
            # Moving an eligible partner into the class of a heaviest row
            # cannot increase either class's maximum width.
            best = None
            for partners in maximal_cliques(vertices & edges[v], edges):
                group = tuple(sorted(partners | {v}))
                cost, tail = solve(vertices.difference(group))
                candidate = widths[v] - threshold + cost
                if best is None or candidate < best[0]:
                    best = candidate, (group, *tail)
            return best

        colors.extend(solve(frozenset(active))[1])
        solve.cache_clear()
    return colors



def split_corrections(flags, widths, t, colors):
    """Where a component coloring is loose, split a vertex into taken and omitted."""
    _, ids = connected_components(flags == 0)
    patches = []
    for component in sorted(set(ids)):
        vertices = {i for i, c in enumerate(ids) if c == component and widths[i] > t}
        if not vertices:
            continue
        groups = [set(c) & vertices for c in colors if set(c) & vertices]

        def upper(live):
            return sum(max((widths[v]-t for v in c & live), default=0) for c in groups)

        @lru_cache(None)
        def best(live):
            if not live:
                return 0
            v = max(live, key=lambda i: (widths[i], -i))
            rest = live - {v}
            return max(best(rest), widths[v]-t + best(frozenset(u for u in rest if flags[u,v])))

        def tree(live, budget):
            if upper(live) <= budget:
                return None
            # Prefer the split with the smallest worst remaining overestimate.
            def score(v):
                rest = live - {v}
                a = upper(rest)
                b = widths[v]-t + upper({u for u in rest if flags[u,v]})
                return max(a,b), a+b, v
            v = min(live, key=score)
            rest = live - {v}
            return [v, tree(rest, budget), tree({u for u in rest if flags[u,v]}, budget-widths[v]+t)]
        budget = best(frozenset(vertices))
        if upper(vertices) > budget:
            patches.append([int(component), tree(vertices, budget)])
        best.cache_clear()
    return patches


def split_upper(flags, widths, t, colors, patches):
    # Distinct conflict components are additive. Leaves inherit a partition
    # already pair-checked on the full graph. No optimization oracle is needed.
    _, ids = connected_components(flags == 0)
    corrections = dict(patches)
    result = 0
    for component in sorted(set(ids)):
        vs = {i for i,c in enumerate(ids) if c == component and widths[i] > t}
        groups = [set(c) & vs for c in colors if set(c) & vs]
        def bound(live, node):
            if node is None:
                return sum(max((widths[v]-t for v in c & live), default=0) for c in groups)
            v, omit, take = node
            if v not in live:
                raise ValueError('split vertex is absent')
            rest = live - {v}
            return max(bound(rest, omit), widths[v]-t + bound({u for u in rest if flags[u,v]}, take))
        result += bound(vs, corrections.get(component))
    return result

def replay(data, flags, widths):
    excess = {}
    for threshold, colors in data['partitions']:
        check(flags, [], colors)
        excess[threshold] = sum(max(0, max(widths[v] for v in c) - threshold) for c in colors)
    corrected = {t:split_upper(flags,widths,t,colors,dict(data["splits"])[t])
                 for t,colors in data["partitions"]}
    gaps = []
    split_gaps = []
    for k, rows in data['cliques']:
        if k != len(rows):
            raise ValueError('wrong clique size')
        check(flags, rows, next(iter(data['partitions']))[1])
        actual = sum(widths[v] for v in rows)
        upper = min(k*t + loss for t, loss in excess.items())
        if actual > upper:
            raise ValueError('lower witness exceeds checked upper bound')
        refined = min(k*t + loss for t,loss in corrected.items())
        if not actual <= refined <= upper:
            raise ValueError("split bounds disagree with witnesses")
        gaps.append(upper - actual)
        split_gaps.append(refined - actual)
    print('pool / sizes / tight / largest gap', data['preloads'], len(gaps), gaps.count(0), max(gaps), 'after splits', split_gaps.count(0), max(split_gaps), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('ledger', type=Path)
    ap.add_argument('archive', type=Path)
    ap.add_argument('--replay', action='store_true')
    args = ap.parse_args()
    with gzip.open(args.ledger, 'rt') as f:
        pools = [r[:2] for r in map(json.loads, f)]
    out = []
    if args.replay:
        with gzip.open(args.archive, 'rt') as f:
            out = json.load(f)
        if [d['preloads'] for d in out] != pools:
            raise ValueError('pool keys disagree')
    for i, keys in enumerate(pools):
        pool = prune_sources([*BASE, *(int(s, 16) for s in keys)])
        flags = witness_graph(pool)
        widths = [len(packing(tuple(sorted({v & POS for v in pool
                                            if not v >> (52+j) & 1 and (v & POS).bit_count() > 1}))))
                  for j in range(468)]
        if not args.replay:
            profile = width_profile(flags, widths)
            cliques = [(k, profile[k][1]) for k in range(97, len(profile))]
            # Limit search to integer slopes of the exact width profile. A
            # matching lower/upper pair certifies optimality without this search.
            slopes = sorted({profile[k][0] - profile[k-1][0] for k, _ in cliques})
            parts = [(t, partition(flags, widths, t)) for t in slopes if t >= 0]
            out.append(dict(preloads=keys, partitions=parts, cliques=cliques,
                            splits=[(t,split_corrections(flags,widths,t,colors)) for t,colors in parts]))
        replay(out[i], flags, widths)
    if not args.replay:
        args.archive.write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(), mtime=0))


if __name__ == '__main__':
    main()
