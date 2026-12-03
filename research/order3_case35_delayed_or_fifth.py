"""Extend every nonempty four-OR branch of an archived delayed-OR frontier."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from pathlib import Path

from order3_case35_delayed_or_frontier import INITIAL, add_generator, cached_children


def extend(job):
    first, tails = job
    passing = []
    for tail in tails:
        path = (first, *tail)
        terms = INITIAL
        for wire in path:
            terms = add_generator(terms, wire)
        next_wires = cached_children(path, terms, 14)
        if next_wires:
            passing.append([list(map(hex, tail)), sorted(map(hex, next_wires))])
    return dict(first=hex(first), checked=len(tails), passing=passing)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    data = json.loads(gzip.decompress(args.archive.read_bytes()))
    if data["prefix"] != ["AND(3,15)", "OR(12,42)"] or data["remaining_or_budget"] != 18:
        raise ValueError("unexpected parent prefix")
    columns = [int(w, 16) for w in data["columns"]]
    jobs = [(columns[first], [[columns[j] for j in tail] for tail in tails])
            for first, counts, tails in data["branches"] if tails]
    with ProcessPoolExecutor(max_workers=4) as pool, args.output.open("x") as stream:
        for row in pool.map(extend, jobs):
            print(json.dumps(row, separators=(",", ":")), file=stream, flush=True)
