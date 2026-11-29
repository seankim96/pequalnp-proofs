"""Compute the exact minimum subcover of replayed pools for a supplied frontier."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import gzip
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_h19_masked_point_pairs import supply_test


def minimum_cover(choices):
    """A certificate chosen for the smallest clause discharges every clause containing it."""
    minimal = []
    for clause in sorted(set(choices), key=lambda s: (len(s), sorted(s))):
        if not clause:
            raise ValueError("some product has no eligible certificate")
        if not any(prev <= clause for prev in minimal):
            minimal.append(clause)

    @lru_cache(None)
    def search(remaining):
        if not remaining:
            return ()
        return min(((line,) + search(tuple(c for c in remaining if line not in c))
                    for line in sorted(remaining[0])), key=lambda s: (len(s), s))

    return sorted(search(tuple(minimal)))


def main(args):
    independent, dependent = frontier(args.frontier, args.digest)
    products = sorted(independent | dependent)
    rows = []
    for path in args.ledgers:
        with gzip.open(path, "rt") as stream:
            rows.extend(json.loads(line) for line in stream)
    with ProcessPoolExecutor(max_workers=4) as workers:
        ranks = list(workers.map(verify, rows, chunksize=4))

    clauses = [set() for _ in products]
    i, j, mask = args.case
    for line, rank in enumerate(ranks, start=1):
        eligible = supply_test([rank], j, i, mask)
        for product, clause in zip(products, clauses):
            if eligible(product):
                clause.add(line)
    chosen = minimum_cover(map(frozenset, clauses))
    selected = set(chosen)
    if not all(selected & clause for clause in clauses):
        raise ValueError("minimum subcover failed to replay")
    print("products / available certificates / minimum", len(products), len(rows), len(chosen))
    print("one-based lines across the supplied ledgers", chosen)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frontier", type=Path)
    parser.add_argument("digest")
    parser.add_argument("ledgers", nargs="+", type=Path)
    parser.add_argument("--case", required=True, nargs=3, type=int)
    main(parser.parse_args())
