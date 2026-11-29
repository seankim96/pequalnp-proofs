"""Search for one OR-floor witness that covers products from several raw point pairs."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_h19_guard_envelopes import least_preload
from order3_case35_h19_raw_frontier_index import remaining
from order3_case35_h19_zero_twelve_certificates import BASE, POS, discover


def find_witness(products):
    # The common column has the shared positive flags and only the negative
    # requirements common to all products after allowing an optional guard.
    return discover(least_preload(products, BASE[32]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("sha256")
    parser.add_argument("output", type=Path)
    parser.add_argument("--groups", type=int, required=True)
    parser.add_argument("--exclude-pair", type=int, nargs=2, action="append", default=[])
    args = parser.parse_args()
    if args.groups < 1:
        parser.error("the number of groups must be positive")
    data = gzip.decompress(args.archive.read_bytes())
    if sha256(data).hexdigest() != args.sha256:
        raise ValueError("starting archive digest mismatch")
    ranks = [(int(a, 16), int(b, 16), k) for a, b, k in json.loads(data)]
    excluded = set(map(tuple, args.exclude_pair))
    groups = defaultdict(set)
    for _, i, j, left, right in remaining(ranks):
        if (i, j) not in excluded:
            for product in left | right:
                groups[product & POS].add(product)
    ordered = sorted(groups.values(), key=lambda batch: (-len(batch), min(batch)))
    chosen = ordered[:args.groups]
    print("eligible groups", len(groups), "tested groups", len(chosen),
          "tested distinct products", sum(map(len, chosen)), flush=True)
    with ProcessPoolExecutor(max_workers=4) as pool, gzip.open(args.output, "wt") as out:
        for row in pool.map(find_witness, chosen):
            if row is not None:
                a, b, certificate, floor = row
                print(json.dumps([a, b, certificate, None, floor], separators=(",", ":")), file=out)
