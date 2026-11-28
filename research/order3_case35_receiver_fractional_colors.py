"""Certify the chromatic numbers of the OR(3,12) residual receiver graphs.

LP and set-cover solutions suggest witnesses. Replay checks only integer
independent-set weights, explicit color classes and the original graph.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from order3_case35_residual_receiver_colors import (
    ALL, PREFIX, ROOT, SIZE, check, layouts, members, remove_resolved, starting_graph,
)

OLD = ROOT / "case35-h19-3-12-colors-51.json.gz"


def independent_sets(graph, possible, chosen=0, excluded=0):
    """Bron–Kerbosch on the complement, returning maximal independent sets."""
    if not possible:
        if not excluded:
            yield chosen
        return
    pivot = min(members(possible | excluded),
                key=lambda v: (possible & (graph[v] | (1 << v))).bit_count())
    for v in members(possible & (graph[pivot] | (1 << pivot))):
        bit = 1 << v
        eligible = ~(bit | graph[v])
        yield from independent_sets(graph, possible & eligible, chosen | bit, excluded & eligible)
        possible ^= bit
        excluded |= bit


def fold_rows(graph):
    live = ALL
    folds = []
    while True:
        before = live
        for v in list(members(live)):
            neighbors = live & graph[v]
            for u in members(live & ~neighbors & ~(1 << v)):
                if not neighbors & ~graph[u]:
                    folds.append((v, u))
                    live ^= 1 << v
                    break
        if live == before:
            return live, folds


def extend_cover(cover, folds):
    colors = {}
    for i, group in enumerate(cover):
        for v in members(group):
            colors.setdefault(v, i)
    for v, u in reversed(folds):
        colors[v] = colors[u]
    return [sum(1 << v for v in range(SIZE) if colors[v] == i)
            for i in sorted(set(colors.values()))]


def search(graph, old):
    clique, colors = int(old[0], 16), [int(c, 16) for c in old[1]]
    lo, hi = check(graph, clique, colors)
    if lo == hi:
        return {}
    live, folds = fold_rows(graph)
    sets = list(independent_sets(graph, live))
    verts = list(members(live))
    index = {v: k for k, v in enumerate(verts)}
    rr, cc = [], []
    for i, subset in enumerate(sets):
        for v in members(subset):
            rr.append(i)
            cc.append(index[v])
    matrix = csc_matrix((np.ones(len(rr)), (rr, cc)), shape=(len(sets), len(verts)))
    lp = linprog(-np.ones(len(verts)), A_ub=matrix, b_ub=np.ones(len(sets)),
                 bounds=(0, None), method="highs", options={"time_limit": 15, "threads": 1})
    if not lp.success:
        return {"lp_status": int(lp.status)}
    weights = [max(0, round(x * 1_000_000)) for x in lp.x]
    divisor = gcd(*weights)
    if not divisor:
        raise ValueError("zero packing objective")
    weights = [v // divisor for v in weights]
    entries = [[v, w] for v, w in zip(verts, weights) if w]
    out = {}
    total = sum(weights)
    bound = int(max(matrix @ np.array(weights, dtype=np.int64)))
    support = sum(1 << v for v, _ in entries)
    if all(not ((support ^ (1 << v)) & ~graph[v]) for v, _ in entries):
        if support.bit_count() > lo:
            out["clique"] = hex(support)
    elif (total + bound - 1) // bound > lo:
        out["weights"], out["capacity"] = entries, bound
    # The dual prices also suggest a short independent-set cover. Rebuild a
    # genuine partition on all original vertices before accepting it.
    support_sets = [s for s, x in zip(sets, lp.ineqlin.marginals) if x < -1e-8]
    uncovered, cover = live, []
    while uncovered:
        best = max(support_sets, key=lambda s: (s & uncovered).bit_count())
        if not (best & uncovered):
            break
        cover.append(best)
        uncovered &= ~best
    if not uncovered and len(cover) < hi:
        updated = extend_cover(cover, folds)
        check(graph, clique, updated)
        out["colors"] = list(map(hex, updated))
    return out


def verify(graph, old, delta):
    cl = int(delta.get("clique", old[0]), 16)
    cols = [int(x, 16) for x in delta.get("colors", old[1])]
    lo, hi = check(graph, cl, cols)
    if "weights" in delta:
        weights = dict(delta["weights"])
        if len(weights) != len(delta["weights"]) or not all(
                0 <= v < SIZE and isinstance(w, int) and w > 0 for v, w in weights.items()):
            raise ValueError("invalid dual support")
        cap = delta["capacity"]
        support = sum(1 << v for v in weights)
        if not isinstance(cap, int) or cap <= 0 or any(
                sum(weights[v] for v in members(s)) > cap for s in independent_sets(graph, support)):
            raise ValueError("an independent set exceeds the claimed capacity")
        lo = max(lo, (sum(weights.values()) + cap - 1) // cap)
    if lo > hi:
        raise ValueError("inconsistent coloring certificates")
    return lo, hi


def job(item):
    graph, key, old, saved, discover = item
    a, b, c, d = map(int, key.split(","))
    graph = remove_resolved(graph, PREFIX[a] | PREFIX[b], PREFIX[c] | PREFIX[d])
    delta = search(graph, old) if discover else saved
    return key, delta, verify(graph, old, delta)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["discover", "verify"])
    parser.add_argument("delta", type=Path)
    parser.add_argument("--workers", type=int, default=3)
    args = parser.parse_args()
    blob = gzip.decompress(OLD.read_bytes())
    if sha256(blob).hexdigest() != "c34ff86bd9b1f1c5215cc1050e0d2504f22700aa31c8f59360de2ac8a4dc3727":
        raise ValueError("old color certificates changed")
    prior = json.loads(blob)
    expected = {",".join(map(str, row)) for row in layouts()}
    if expected != set(prior):
        raise ValueError("incomplete canonical layout list")
    discover = args.action == "discover"
    saved = {} if discover else json.loads(gzip.decompress(args.delta.read_bytes()))
    if saved.keys() - expected:
        raise ValueError("unknown layout in delta")
    graph = starting_graph(True)
    jobs = [(graph, k, prior[k], saved.get(k, {}), discover) for k in sorted(prior)]
    bounds, bits = Counter(), Counter()
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for i, (k, delta, (lo, hi)) in enumerate(pool.map(job, jobs), 1):
            if delta:
                saved[k] = delta
            bounds[lo, hi] += 1
            bits[(lo - 1).bit_length(), (hi - 1).bit_length()] += 1
            if discover and not i % 100:
                print("processed", i, flush=True)
    if discover:
        raw = json.dumps(saved, sort_keys=True, separators=(",", ":")).encode()
        args.delta.write_bytes(gzip.compress(raw, mtime=0))
    print("layouts", sum(bounds.values()), "exact chromatic numbers",
          sum(count for (lo, hi), count in bounds.items() if lo == hi))
    print("bit bounds", sorted(bits.items()))
    print("chromatic intervals", sorted(bounds.items()))
