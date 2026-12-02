"""Compare per-target and uniform guard choices on every pair of frontier columns."""
import argparse
from collections import Counter
import gzip
from itertools import combinations
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_signed_witness_table import BASE, POS

NEG = ((1 << 520) - 1) ^ POS


def reads(d, target, g):
    def covers(wire):
        return not (target & POS & ~wire or wire & NEG & ~target)
    return int(covers(d)) | (int(covers(d & g)) << 1)


def gap_rows(a, b, g):
    unsafe_a = bool(a & POS & ~g)
    unsafe_b = bool(b & POS & ~g)
    if unsafe_a == unsafe_b:
        return 0
    raw, maskable = (a, b) if unsafe_a else (b, a)
    return NEG & ~g & raw & ~maskable


def audit(products, donors):
    guard = BASE[32]
    anchor = BASE[3] & BASE[15]
    columns = sorted(products | {anchor})
    options = {t: [reads(d, t, guard) for d in donors] for t in columns}
    counts = Counter()
    example = None
    for a, b in combinations(columns, 2):
        rows = gap_rows(a, b, guard)
        counts['pairs'] += 1
        if rows:
            counts['pairs admitting a separating donor'] += 1
            first = rows & -rows
            sparse = ((a | b) & POS) | first
            x, y = reads(sparse, a, guard), reads(sparse, b, guard)
            if not x or not y or x & y:
                raise ValueError('canonical one-negative donor failed')
            if example is None:
                example = hex(a), hex(b), first.bit_length() - 1 - 52, hex(sparse)
        for d, x, y in zip(donors, options[a], options[b]):
            if x and y:
                counts['flexible donor/pair incidences'] += 1
                if bool(rows & d) != (not (x & y)):
                    raise ValueError('negative-row criterion disagrees with direct reads')
                if not (x & y):
                    counts['flexible-only donor/pair incidences'] += 1
    print('columns / distinct recorded donors', len(columns), len(donors))
    for key in ('pairs', 'pairs admitting a separating donor', 'flexible donor/pair incidences',
                'flexible-only donor/pair incidences'):
        print(key, counts[key])
    print('first canonical example (targets, negative row index, donor)', example)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('frontier', type=Path)
    cli.add_argument('digest')
    cli.add_argument('ledger', nargs='+')
    args = cli.parse_args()
    left, dep = frontier(args.frontier, args.digest)
    donors = set()
    for path in args.ledger:
        with gzip.open(path, 'rt') as stream:
            for line in stream:
                a, b, _ = verify(json.loads(line))
                donors.update((a, b))
    audit(left | dep, sorted(donors))
