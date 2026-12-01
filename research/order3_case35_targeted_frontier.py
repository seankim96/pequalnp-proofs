"""Seek stronger suffix OR certificates for the products below a chosen floor."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import gzip
import json
from pathlib import Path
from random import Random

from order3_case35_grouped_prefix_frontier import frontier, groups, verify
from order3_case35_h19_guard_envelopes import least_preload
from order3_case35_h19_masked_point_pairs import supply_test
from order3_case35_h19_zero_twelve_certificates import BASE, discover


def try_floor(batch, order, target):
    witness = discover(least_preload(batch, BASE[32]), order)
    if witness and witness[-1] >= target:
        a, d, cert, floor = witness
        return [a, d, cert, None, floor]
    return None


def main(args):
    left, right = frontier(args.frontier, args.digest)
    products = left | right
    prior = [json.loads(line) for path in args.prior for line in gzip.open(path)]
    i, j, mask = args.case
    order = list(range(468))
    if args.seed:
        Random(args.seed).shuffle(order)
    with ProcessPoolExecutor(max_workers=3) as workers, gzip.open(args.output, 'wt') as out:
        ranks = [r for r in workers.map(verify, prior) if r[-1] >= args.target]
        def remaining():
            if not ranks:
                return products.copy()
            covers = supply_test(ranks, j, i, mask)
            return {p for p in products if not covers(p)}
        initial = remaining()
        pending = list(groups(initial, args.width))
        print('initial products / groups', len(initial), len(pending), flush=True)
        while pending:
            children = []
            sizes = Counter()
            search = partial(try_floor, order=order, target=args.target)
            for batch, record in zip(pending, workers.map(search, pending)):
                sizes[len(batch), bool(record)] += 1
                if record:
                    ranks.append(verify(record))
                    print(json.dumps(record, separators=(',', ':')), file=out)
                elif len(batch) > 1:
                    mid = len(batch) // 2
                    children.extend([batch[:mid], batch[mid:]])
            need = remaining()
            pending = [subset for batch in children if (subset := [p for p in batch if p in need])]
            print('group outcomes / uncovered', sorted(sizes.items()), len(need), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frontier', type=Path)
    parser.add_argument('digest')
    parser.add_argument('output', type=Path)
    parser.add_argument('prior', nargs='+', type=Path)
    parser.add_argument('--case', type=int, nargs=3, required=True)
    parser.add_argument('--target', type=int, required=True)
    parser.add_argument('--width', type=int, default=4)
    parser.add_argument('--seed', type=int, default=0)
    args = parser.parse_args()
    if args.width < 1 or args.target < 20:
        parser.error("positive group width and a target of at least 20 are required")
    main(args)
