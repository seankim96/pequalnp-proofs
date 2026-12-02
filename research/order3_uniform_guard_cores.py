"""Find minimal obstructions to a single uniform guarded read in each two-donor record."""
import argparse
from collections import Counter
import gzip
from itertools import combinations
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_signed_witness_table import BASE, POS


def options(target, reads):
    """One bit per read that preserves the target's signed row constraints."""
    return sum(1 << i for i, wire in enumerate(reads)
               if target & POS & ~wire == 0 and wire & ~POS & ~target == 0)


def intersection(signatures):
    shared = 15
    for signature in signatures:
        shared &= signature
    return shared


def audit(products, records):
    sizes = Counter()
    example = None
    for number, (a, b, _) in enumerate(records, 1):
        reads = a, a & BASE[32], b, b & BASE[32]
        reps = {}
        for target in sorted(products):
            reps.setdefault(options(target, reads), target)
        # Duplicate signatures cannot appear together in a minimal obstruction.
        # Each essential signature eliminates its own private read, hence at
        # most four signatures can occur before applying the sharper Lean bound.
        for size in range(1, 5):
            for core in combinations(sorted(reps), size):
                if intersection(core) or not all(intersection(core[:i] + core[i+1:])
                                                 for i in range(size)):
                    continue
                if size > 3:
                    raise ValueError('violates the two-donor bound')
                sizes[size] += 1
                if size == 3 and example is None:
                    example = number, core, [hex(reps[v]) for v in core]
    print('minimal signature sets by size (summed over records)', sorted(sizes.items()))
    print('first size-three witness (record, option masks, columns)', example)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('frontier', type=Path)
    cli.add_argument('digest')
    cli.add_argument('ledger', nargs='+')
    args = cli.parse_args()
    left, dep = frontier(args.frontier, args.digest)
    records = []
    for path in args.ledger:
        with gzip.open(path, 'rt') as stream:
            records.extend(verify(json.loads(line)) for line in stream)
    print("products only")
    audit(left | dep, records)
    print("products plus fixed AND(3,15) anchor")
    audit(left | dep | {BASE[3] & BASE[15]}, records)
