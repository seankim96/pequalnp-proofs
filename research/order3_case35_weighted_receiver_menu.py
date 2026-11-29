"""Certify optimal independently prepared receiver menus, charging missing guarded columns."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from order3_case35_receiver_menu import observations, prefix_sources, maximal


def guard_costs(layouts):
    wires = prefix_sources()
    present = set(wires)
    return {(i, j, mask): len({wires[k] & wires[32] for bit, k in enumerate((i, j))
                               if mask & (1 << bit)} - present)
            for i, j, mask in layouts}


def discover(table, costs, price, scale):
    layouts = list(table)
    tags = [(op, w) for op in (0, 1)
            for w in maximal({p[op] for p in table.values()})]
    index = {tag: k for k, tag in enumerate(tags)}
    witness = {}
    rows, cols = [], []
    for j, layout in enumerate(layouts):
        for tag in enumerate(table[layout]):
            if tag in index:
                rows.append(index[tag])
                cols.append(j)
                witness[tag] = layout
    matrix = coo_matrix(([-1] * len(rows), (rows, cols)), shape=(len(tags), len(layouts))).tocsr()
    res = linprog([price + scale * costs[p] for p in layouts], A_ub=matrix,
                  b_ub=-np.ones(len(tags)), bounds=(0, None), method="highs-ds",
                  options={"time_limit": 60})
    if not res.success:
        raise RuntimeError(f"no LP optimum: {res.message}")
    menu = [p for p, x in zip(layouts, res.x) if round(x)]
    dual = [[tag[0], *witness[tag], round(-x)] for tag, x in zip(tags, res.ineqlin.marginals)
            if round(-x)]
    return {"price": price, "scale": scale, "menu": menu, "dual": dual}


def verify(table, costs, record):
    # Check all original observations, with no LP result, matching or maxima as input.
    price, scale = record["price"], record["scale"]
    menu = [tuple(p) for p in record["menu"]]
    weights = [{}, {}]
    if any(type(k) != int or k < 0 for k in (price, scale)) or len(menu) != len(set(menu)):
        raise ValueError("invalid menu or price")
    for op, i, j, m, value in record["dual"]:
        if op not in (0, 1) or type(value) != int or value <= 0:
            raise ValueError("invalid dual term")
        w = table[i, j, m][op]
        if w in weights[op]:
            raise ValueError("repeated dual observation")
        weights[op][w] = value
    neg = ((1 << 468) - 1) << 52
    def supplies(d, w):
        return not ((w ^ neg) & ~(d ^ neg))
    loads = [{}, {}]
    for op in (0, 1):
        donors = {table[p][op] for p in menu}
        for w in {v[op] for v in table.values()}:
            if not any(supplies(d, w) for d in donors):
                raise ValueError("missing observation")
            loads[op][w] = sum(v for t, v in weights[op].items() if supplies(w, t))
    for p, (a, b) in table.items():
        if loads[0][a] + loads[1][b] > price + scale * costs[p]:
            raise ValueError("layout exceeds dual capacity")
    total = sum(price + scale * costs[p] for p in menu)
    bound = sum(sum(side.values()) for side in weights)
    if total != bound:
        raise ValueError("upper and lower bounds differ")
    print("entry price / guard price / layouts / guard ANDs / primal / dual / cost histogram",
          price, scale, len(menu), sum(costs[p] for p in menu), total, bound,
          sorted(Counter(costs[p] for p in menu).items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["discover", "verify"])
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    table = observations()
    costs = guard_costs(table)
    prices = [(1, 1), (1, 0), (0, 1)]
    if args.mode == "discover":
        recs = [discover(table, costs, p, s) for p, s in prices]
        # Try the equal-price optimum as a common primal witness. The exact
        # verifications below must also attain each separate dual bound.
        for rec in recs[1:]:
            rec["menu"] = recs[0]["menu"]
    else:
        recs = json.loads(gzip.decompress(args.file.read_bytes()))
    if [(r["price"], r["scale"]) for r in recs] != prices:
        raise ValueError("unexpected objectives")
    if not all(rec["menu"] == recs[0]["menu"] for rec in recs):
        raise ValueError("expected a simultaneous primal witness")
    for rec in recs:
        verify(table, costs, rec)
    if args.mode == "discover":
        args.file.write_bytes(gzip.compress(json.dumps(recs, separators=(",", ":")).encode(), mtime=0))
