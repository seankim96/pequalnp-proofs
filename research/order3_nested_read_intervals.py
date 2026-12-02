"""Audit signed-read intervals and pair obstructions on case 35's left-masked OR(16,43)."""
import argparse
import gzip
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_signed_witness_table import BASE, POS


def interval(target, reads):
    # First index supplying the positives, last index allowed on the negatives.
    lower = next((i for i, wire in enumerate(reads) if not (target & POS & ~wire)), len(reads))
    upper = max((i for i, wire in enumerate(reads) if not (wire & ~POS & ~target)), default=-1)
    direct = {i for i, wire in enumerate(reads) if not ((target & POS & ~wire) | (wire & ~POS & ~target))}
    if direct != set(range(lower, upper + 1)):
        raise ValueError('non-interval signed read')
    return lower, upper


def audit(targets, donors):
    counts = Counter()
    pair_obstructions = 0
    for donor in sorted(donors):
        reads = [donor & BASE[32] & BASE[16], donor & BASE[32], donor]
        bounds = [interval(t, reads) for t in targets]
        # Compare pair obstructions with an independent simultaneous three-target read.
        for triple in combinations(range(len(bounds)), 3):
            spans = [bounds[i] for i in triple]
            pairwise = all(max(a, b) <= min(c, d) for (a, c), (b, d) in combinations(spans, 2))
            selected = [targets[i] for i in triple]
            joint = any(all(not ((t & POS & ~w) | (w & ~POS & ~t)) for t in selected) for w in reads)
            if joint != pairwise:
                raise ValueError('pair criterion disagrees with direct triple read')
            counts[joint] += 1
            if not joint and all(a <= b for a, b in spans):
                pair_obstructions += 1
    print('targets / donors', len(targets), len(donors))
    print('donor-triples / feasible / obstructed', sum(counts.values()), counts[True], counts[False])
    print('obstructed despite three individually feasible targets', pair_obstructions)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('frontier')
    cli.add_argument('digest')
    cli.add_argument('ledger')
    args = cli.parse_args()
    left, dependent = frontier(Path(args.frontier), args.digest)
    columns = sorted(left | dependent | {BASE[3] & BASE[15]})
    with gzip.open(args.ledger, 'rt') as stream:
        donors = {d for line in stream for d in verify(json.loads(line))[:2]}
    audit(columns, donors)
