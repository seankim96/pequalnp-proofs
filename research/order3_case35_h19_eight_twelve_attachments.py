"""Intersect the OR(8,12) sixth-AND frontier with all eleven other point attachments."""
from hashlib import sha256
from itertools import combinations_with_replacement
import gzip
import json
from pathlib import Path

from order3_case35_h19_masked_point_pairs import dominates, guard_unions, prefix_sources

ROOT = Path(__file__).parent / "results"
EXPECTED = "8aa52d6f5b927cea849a57934f043a4dd8dcaed3b98dbfdfcb80b275a4871264"


def attachment_hits(frontier, point):
    prefix = prefix_sources()
    guard = prefix[32]
    third = prefix[8] | prefix[12]
    fourth = third | prefix[point]
    sources = [*prefix, third, fourth]
    old = set(sources)
    fifths = guard_unions(sources)

    def keep(product):
        return (product in frontier and not dominates(fourth, product)
                and not dominates(fourth & guard, product))

    def products(a, b):
        p = a & b
        return {value for value in (p, p & guard) if keep(value)}

    older = set().union(*(products(a, b) for a, b in combinations_with_replacement(old, 2)))
    residual = set()
    live_fifths = 0
    for z in fifths:
        possible = older | products(z, z)
        for a in old:
            possible.update(products(a, z))
        left = {p for p in possible if not dominates(z, p) and not dominates(z & guard, p)}
        live_fifths += bool(left)
        residual.update(left)
    return len(fifths), live_fifths, residual


def branch_frontier():
    data = gzip.decompress((ROOT / "case35-h19-8-12-sixth-frontier-50.json.gz").read_bytes())
    if sha256(data).hexdigest() != EXPECTED:
        raise ValueError("unexpected OR(8,12) frontier")
    return {int(w, 16) for group in json.loads(data).values() for w in group}


if __name__ == "__main__":
    import argparse
    from collections import Counter
    from concurrent.futures import ProcessPoolExecutor
    from order3_case35_h19_masked_point_pairs import frontier_bytes, supply_test
    from order3_case35_h19_zero_twelve_certificates import discover, maximal, verify

    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--discover", type=Path)
    group.add_argument("--verify", type=Path)
    parser.add_argument("--write-residual", type=Path)
    args = parser.parse_args()
    if args.write_residual and not args.verify:
        parser.error("--write-residual requires --verify")
    frontier = branch_frontier()
    print("point,fifth_columns,fifths_with_survivors,distinct_products")
    cases = {}
    for point in range(13):
        if point in (8, 12):
            continue
        count, live, cases[point] = attachment_hits(frontier, point)
        print(point, count, live, len(cases[point]), sep=",", flush=True)
    if args.discover:
        reps = maximal(set.union(*cases.values()))
        with ProcessPoolExecutor(max_workers=4) as pool, gzip.open(args.discover, "wt") as log:
            for cert in pool.map(discover, reps):
                if cert is not None:
                    print(json.dumps(cert, separators=(",", ":")), file=log)
    if args.verify:
        with ProcessPoolExecutor(max_workers=4) as pool, gzip.open(args.verify, "rt") as log:
            ranks = list(pool.map(verify, map(json.loads, log), chunksize=4))
        supplied = supply_test(ranks, 12, 8)
        print("checked floors", sorted(Counter(k for _, _, k in ranks).items()))
        print("surviving products by point", [(p, sum(not supplied(v) for v in values))
                                               for p, values in cases.items()])
        data = gzip.decompress((ROOT / "case35-h19-8-12-sixth-frontier-50.json.gz").read_bytes())
        left, right = ({int(v, 16) for v in json.loads(data)[key] if not supplied(int(v, 16))}
                       for key in ("independent", "dependent"))
        remaining = frontier_bytes(left, right)
        print("full pair after attachment witnesses", len(left), len(right), len(left | right),
              len(maximal(left | right)), sha256(remaining).hexdigest())
        if args.write_residual:
            args.write_residual.write_bytes(gzip.compress(remaining, mtime=0))
