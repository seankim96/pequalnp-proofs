"""Replay each source deletion and compose its guarded read down to the final bank."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_h19_or4_44 import prune_sources
from order3_case35_star_preloads import dominates
from order3_case35_signed_witness_table import BASE, supplies


def audit(pool):
    guard = pool[32]
    bank = list(pool)
    # Each original column tracks one current wire, a guard bit and the hop count.
    routes = [(j, False, 0) for j in range(len(bank))]
    for i, value in enumerate(bank):
        if i == 32:
            continue
        donor = next(((j, m) for j, wire in enumerate(bank) if i != j
                      for m in (False, True) if dominates(wire & guard if m else wire, value)), None)
        if donor is None:
            continue
        j, masked = donor
        routes = [(j, m or masked, hops + 1) if k == i else (k, m, hops)
                  for k, m, hops in routes]
        bank[i] = 0
    if bank != prune_sources(pool):
        raise ValueError('pruned bank mismatch')
    counts = Counter()
    for original, (j, masked, hops) in zip(pool, routes):
        for prior in (False, True):
            if not dominates(bank[j] & guard if masked or prior else bank[j],
                             original & guard if prior else original):
                raise ValueError('composed read lost a signed row')
        counts[hops, masked] += 1
    return counts


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('frontier', type=Path)
    cli.add_argument('digest')
    cli.add_argument('ledger', nargs='+')
    args = cli.parse_args()
    counts = Counter()
    left, dependent = frontier(args.frontier, args.digest)
    floors = dict.fromkeys(left | dependent, 0)
    guard = BASE[32]
    anchor = BASE[3] & BASE[15]
    banks = 0
    for path in args.ledger:
        with gzip.open(path, 'rt') as lines:
            for line in lines:
                a, b, floor = verify(json.loads(line))
                counts.update(audit([*BASE, a, b]))
                if supplies(a, anchor, guard) or supplies(b, anchor, guard):
                    for product in floors:
                        if supplies(a, product, guard) or supplies(b, product, guard):
                            floors[product] = max(floors[product], floor)
                banks += 1
    print('banks / source routes', banks, sum(counts.values()))
    print('(hops, final guard bit) / routes', sorted(counts.items()))
    print('best supplied floors (0 = unresolved)', sorted(Counter(floors.values()).items()))
