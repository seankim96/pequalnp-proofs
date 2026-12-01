"""Minimize the split nodes needed to preserve an archived width profile.

The search permits removal of whole thresholds or subtrees, keeping the
recorded partitions and split vertices. Costs count retained internal nodes
first, then retained thresholds. Each resulting certificate is replayed.
"""
import argparse
import gzip
import json
from pathlib import Path

from scipy.sparse.csgraph import connected_components
from order3_case35_threshold_colors import (
    BASE, POS, check, packing, prune_sources, split_upper, witness_graph,
)


def nondominated(candidates):
    # Lower costs precede higher costs. Keep a cost only if its bound improves.
    best = None
    result = []
    for cost, bound, witness in sorted(candidates, key=lambda item: item[:2]):
        if best is None or bound < best:
            result.append((cost, bound, witness))
            best = bound
    return result


def threshold_choices(flags, widths, component_ids, threshold, colors, patches):
    all_choices = [(0, 0, [])]
    for component in sorted(set(component_ids)):
        vertices = {u for u, label in enumerate(component_ids)
                    if label == component and widths[u] > threshold}
        groups = [set(c) & vertices for c in colors if vertices.intersection(c)]

        def visit(live, node):
            leaf = sum(max((widths[u] - threshold for u in c & live), default=0) for c in groups)
            choices = [(0, leaf, None)]
            if node is not None:
                v, omit, take = node
                if v not in live:
                    raise ValueError('split vertex outside retained pool')
                rest = live - {v}
                without = visit(rest, omit)
                with_v = visit({u for u in rest if flags[u, v]}, take)
                choices.extend((1 + i + j, max(a, b + widths[v] - threshold), [v, lo, hi])
                               for i, a, lo in without for j, b, hi in with_v)
            return nondominated(choices)

        local = visit(vertices, patches.get(component))
        all_choices = nondominated(
            (i + j, a + b, kept + ([[int(component), tree]] if tree is not None else []))
            for i, a, kept in all_choices for j, b, tree in local
        )
    return all_choices


def count_nodes(tree):
    return 0 if tree is None else 1 + count_nodes(tree[1]) + count_nodes(tree[2])


def prune(data):
    pool = prune_sources([*BASE, *(int(s, 16) for s in data['preloads'])])
    flags = witness_graph(pool)
    widths = [len(packing(tuple(sorted({v & POS for v in pool
                                        if not v >> (52+j) & 1 and (v & POS).bit_count() > 1}))))
              for j in range(468)]
    _, labels = connected_components(flags == 0)
    patches = dict(data['splits'])
    parts = dict(data['partitions'])
    sizes = [k for k, _ in data['cliques']]
    options = {}
    full_bounds = {}
    for t, colors in parts.items():
        check(flags, [], colors)
        full_bounds[t] = split_upper(flags, widths, t, colors, patches[t])
        options[t] = threshold_choices(flags, widths, labels, t, colors, dict(patches[t]))
    target = [min(k*t + b for t, b in full_bounds.items()) for k in sizes]
    for (k, rows), bound in zip(data['cliques'], target):
        check(flags, rows, next(iter(parts.values())))
        if len(rows) != k or sum(widths[u] for u in rows) > bound:
            raise ValueError('invalid lower witness')

    # States record the cheapest way to match the full envelope on a set of sizes.
    states = {0: ((0, 0), [])}
    for t, choices in options.items():
        updated = dict(states)
        for nodes, bound, trees in choices:
            hit = sum(1 << i for i, k in enumerate(sizes) if k*t + bound == target[i])
            for mask, ((n, p), witness) in states.items():
                cost = (n + nodes, p + 1)
                combined = mask | hit
                if combined not in updated or cost < updated[combined][0]:
                    updated[combined] = cost, witness + [(t, trees)]
        states = updated
    optimum, kept = states[(1 << len(sizes)) - 1]
    replay = {t: split_upper(flags, widths, t, parts[t], trees) for t, trees in kept}
    actual_nodes = sum(count_nodes(tree) for _, trees in kept for _, tree in trees)
    if (actual_nodes, len(kept)) != optimum or any(
            min(k*t + b for t, b in replay.items()) != expected for k, expected in zip(sizes, target)):
        raise ValueError('pruned certificate failed replay')
    original_nodes = sum(count_nodes(tree) for trees in patches.values() for _, tree in trees)
    print('sizes / original nodes, thresholds / optimal nodes, thresholds / retained thresholds',
          len(sizes), (original_nodes, len(parts)), optimum, [t for t, _ in kept], flush=True)
    return dict(preloads=data['preloads'], partitions=[(t, parts[t]) for t, _ in kept],
                splits=kept, cliques=data['cliques'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    with gzip.open(args.archive, 'rt') as stream:
        result = [prune(data) for data in json.load(stream)]
    args.output.write_bytes(gzip.compress(json.dumps(result, separators=(',', ':')).encode(), mtime=0))
