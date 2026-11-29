"""Discover and replay grouped two-preload exclusions on an authenticated raw third-OR frontier."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_h19_guard_envelopes import least_preload
from order3_case35_h19_masked_point_pairs import frontier_bytes, supply_test
from order3_case35_h19_weighted_floor import discover_weighted
from order3_case35_h19_and_or_and import check_record
from order3_case35_h19_zero_twelve_certificates import BASE, POS, discover, maximal


def frontier(path, digest):
    data = gzip.decompress(path.read_bytes())
    if sha256(data).hexdigest() != digest:
        raise ValueError("unexpected starting frontier")
    case = json.loads(data)
    return [{int(x, 16) for x in case[key]} for key in ("independent", "dependent")]


def groups(products, width):
    # Favor a small increase in required positive flags, then a small loss of
    # permitted negative rows. The actual coverage is checked independently.
    todo = set(maximal(products))
    while todo:
        first = max(todo, key=lambda p: ((p & POS).bit_count(), p))
        batch = [first]
        todo.remove(first)
        value = least_preload(batch, BASE[32])
        while todo and len(batch) < width:
            def cost(p):
                joined = least_preload([*batch, p], BASE[32])
                return ((joined & POS).bit_count(), ((value ^ joined) >> 52).bit_count(), p)
            p = min(todo, key=cost)
            todo.remove(p)
            batch.append(p)
            value = least_preload(batch, BASE[32])
        yield batch


def try_group(batch):
    group = least_preload(batch, BASE[32])
    simple = discover(group)
    if simple:
        a, d, certificate, k = simple
        return [a, d, certificate, None, k], []
    if len(batch) == 1:
        return None, []
    mid = len(batch) // 2
    return None, [batch[:mid], batch[mid:]]


def verify(row):
    a, d, cert, extra, floor = row
    rank = check_record((int(a, 16), int(d, 16), cert, extra))
    if rank[2] != floor:
        raise ValueError("a replayed floor changed")
    return rank


def run(args):
    left, right = frontier(args.frontier, args.sha256)
    i, j = args.pair
    with ProcessPoolExecutor(max_workers=4) as pool:
        if args.mode == "discover":
            pending = list(groups(left | right, args.group_size))
            with gzip.open(args.ledger, "wt") as log:
                while pending:
                    todo = []
                    outcomes = Counter()
                    for batch, (witness, children) in zip(pending, pool.map(try_group, pending)):
                        todo.extend(children)
                        outcomes[len(batch), bool(witness)] += 1
                        if witness:
                            print(json.dumps(witness, separators=(",", ":")), file=log)
                    print("group size, passed:", sorted(outcomes.items()), flush=True)
                    pending = todo
            return
        if args.mode == "weighted":
            with gzip.open(args.ledger, "wt") as log:
                products = maximal(left | right)
                for p, (record, statuses) in zip(products, pool.map(discover_weighted, products)):
                    print(hex(p), "MILP statuses", statuses, "floor", record[-1] if record else None, flush=True)
                    if record:
                        print(json.dumps(record, separators=(",", ":")), file=log)
            return
        with gzip.open(args.ledger, "rt") as stream:
            ranks = list(pool.map(verify, map(json.loads, stream), chunksize=4))
    print("floor histogram", sorted(Counter(k for _, _, k in ranks).items()))
    if ranks:
        covers = supply_test(ranks, j, i, args.mask)
        left, right = ({p for p in group if not covers(p)} for group in (left, right))
    data = frontier_bytes(left, right)
    print("independent, dependent, union, maximal", len(left), len(right), len(left | right),
          len(maximal(left | right)), sha256(data).hexdigest(), flush=True)
    if args.output:
        args.output.write_bytes(gzip.compress(data, mtime=0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["discover", "weighted", "verify"])
    parser.add_argument("frontier", type=Path)
    parser.add_argument("sha256")
    parser.add_argument("ledger", type=Path)
    parser.add_argument("--pair", required=True, type=int, nargs=2)
    parser.add_argument("--mask", type=int, choices=range(4), default=0,
                        help="guard-mask bits on the two OR operands during replay")
    parser.add_argument("--group-size", type=int, default=4)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.group_size < 1:
        parser.error("group size must be positive")
    run(args)
