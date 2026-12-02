"""Count minimal target obstructions for two independent nested reads."""
import argparse
from collections import Counter
import gzip
from itertools import combinations_with_replacement, product
import json
from math import comb, prod
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_signed_witness_table import BASE, POS


def settings(target, unions, positives):
    return sum(1 << i for i, wire in enumerate(unions)
               if not (target & positives & ~wire or wire & ~positives & ~target))


def triple_counts(columns, chains, positives):
    unions = [a | b for a, b in product(*chains)]
    counts = Counter(settings(t, unions, positives) for t in columns)
    totals = Counter()
    for group in combinations_with_replacement(sorted(counts), 3):
        a, b, c = group
        multiplicity = prod(comb(counts[s], copies) for s, copies in Counter(group).items())
        if not multiplicity:
            continue
        if not all(group):
            kind = 'singleton'
        elif not (a & b and b & c and a & c):
            kind = 'pair'
        elif not a & b & c:
            kind = 'triple'
        else:
            kind = 'feasible'
        totals[kind] += multiplicity
    assert sum(totals.values()) == comb(len(columns), 3)
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frontier', type=Path)
    parser.add_argument('digest')
    parser.add_argument('ledger', nargs='+')
    args = parser.parse_args()
    # Bit zero is the common positive. Each raw donor introduces a private negative.
    # Every pair of targets can be served, but all three require incompatible settings.
    assert triple_counts([7, 2, 4], [[3, 0], [5, 0]], 1) == {'triple': 1}
    left, dep = frontier(args.frontier, args.digest)
    columns = left | dep | {BASE[3] & BASE[15]}
    banks = set()
    for path in args.ledger:
        with gzip.open(path, 'rt') as stream:
            for line in stream:
                a, b, _ = verify(json.loads(line))
                banks.add(tuple(sorted((a, b))))
    totals = Counter()
    for bank in sorted(banks):
        chains = [[d, d & BASE[32], d & BASE[32] & BASE[16]] for d in bank]
        totals.update(triple_counts(columns, chains, POS))
    print('distinct columns / distinct unordered banks', len(columns), len(banks))
    print('donor-bank/triple incidences', sum(totals.values()))
    print('minimal obstruction size 1 / 2 / 3; feasible',
          *(totals[k] for k in ('singleton', 'pair', 'triple', 'feasible')))


if __name__ == '__main__':
    main()
