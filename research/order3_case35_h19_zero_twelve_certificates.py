"""Discover or replay two-preload OR-floor witnesses for OR(0,12)."""
import argparse
import gzip
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from hashlib import sha256
from pathlib import Path

import numpy as np
from order3_case35_colored_trace import witness_graph
from order3_case35_h19_and_or_and import check_record
from order3_case35_h19_masked_point_pairs import dominates, parent_pool, supply_test
from order3_case35_h19_or4_44 import prune_sources

ROOT = Path(__file__).parent / "results"
BASE = list(parent_pool())
POS = (1 << 52) - 1
FULL = (1 << 520) - 1


def envelope(p):
    return p if p & POS & ~BASE[32] else p | (FULL & ~POS & ~BASE[32])


def frontier():
    data = gzip.decompress((ROOT / "case35-h19-0-12-sixth-frontier-49.json.gz").read_bytes())
    if sha256(data).hexdigest() != "6668540e7e91efd1487272103df0f705589ed31210fa53469ecae45b34548000":
        raise ValueError("unexpected parent frontier")
    return {int(x,16) for xs in json.loads(data).values() for x in xs}


def maximal(ps):
    result = []
    for p in sorted(ps, key=lambda w: ((w & POS).bit_count() - (w >> 52).bit_count(), w), reverse=True):
        if not any(dominates(w, p) for w in result):
            result.append(p)
    return result


def independent(graph, rows):
    conflict = graph[np.ix_(rows,rows)] == 0
    np.fill_diagonal(conflict,False)
    degree = conflict.sum(axis=1)
    live = np.ones(len(rows),dtype=bool)
    selected = []
    while live.any():
        i = int(np.argmin(np.where(live,degree,1000)))
        selected.append(rows[i])
        removed = live & conflict[i]
        removed[i] = True
        degree -= conflict[:,removed].sum(axis=1)
        live &= ~removed
    return selected


@lru_cache(maxsize=4096)
def packing(masks):
    adj = [0]*52
    for mask in masks:
        for i in range(52):
            if mask >> i & 1:
                adj[i] |= mask ^ (1 << i)

    @lru_cache(None)
    def choose(live):
        forced = 0
        best_degree = 0
        pivot = 0
        for i in range(52):
            if live >> i & 1:
                degree = (live & adj[i]).bit_count()
                if degree == 0:
                    forced |= 1 << i
                elif degree > best_degree:
                    best_degree, pivot = degree, i
        if forced:
            return forced | choose(live ^ forced)
        if not live:
            return 0
        rest = live ^ (1 << pivot)
        with_pivot = (1 << pivot) | choose(rest & ~adj[pivot])
        without = choose(rest)
        return max((with_pivot, without),key=int.bit_count)
    result = choose(POS)
    return [i for i in range(52) if result >> i & 1]


def discover(p, negative_order=None):
    a, d = envelope(BASE[3]&BASE[15]), envelope(p)
    pool = prune_sources([*BASE, a, d])
    graph = witness_graph(pool)
    ordered = list(range(468)) if negative_order is None else negative_order
    rows = independent(graph, ordered)
    off = independent(graph, [j for j in ordered if not BASE[32] >> (52+j) & 1])
    if len(rows) <= 128 or len(off) <= 64:
        return None
    tests = []
    for j in rows:
        masks = tuple(sorted({v & POS for v in pool if not v >> (52+j) & 1 and (v & POS).bit_count()>1}))
        tests.append([j, packing(masks)])
    cert = dict(packs=tests,guard=off)
    try:
        _, _, floor = check_record((a,d,cert,None))
    except ValueError:
        return None
    return [hex(a),hex(d),cert,floor]


def verify(row):
    a,d,cert,k = row
    rank = check_record((int(a,16),int(d,16),cert,None))
    if rank[2] != k:
        raise ValueError("recorded floor differs")
    return rank


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("discover","verify"))
    parser.add_argument("ledger",type=Path)
    parser.add_argument("--remaining",type=Path)
    args = parser.parse_args()
    ps = frontier()
    reps = maximal(ps)
    with ProcessPoolExecutor(max_workers=4) as workers:
        if args.mode == "discover":
            with gzip.open(args.ledger,"wt") as f:
                for row in workers.map(discover,reps):
                    if row is not None:
                        print(json.dumps(row,separators=(",",":")),file=f)
        else:
            with gzip.open(args.ledger,"rt") as f:
                ranks = list(workers.map(verify,map(json.loads,f),chunksize=4))
            supplied = supply_test(ranks,12,0)
            left = {p for p in ps if not supplied(p)}
            from order3_case35_h19_fourth_after_zero_twelve import census
            rows, representatives = census(supplied)
            if args.remaining:
                args.remaining.write_bytes(gzip.compress(json.dumps(sorted(map(hex,left)),separators=(",",":")).encode(),mtime=0))
            print("unresolved fourth branches", sum(r[4]=="representative" for r in rows), "products on representatives",len(representatives))
            print("floor histogram",sorted(Counter(k for _,_,k in ranks).items()))
            print("products",len(ps),len(left),"maximal representatives",len(reps),len(maximal(left)))
            if left or representatives or any(row[3] for row in rows):
                raise ValueError("the witness ledger leaves candidates on OR(0,12)")
