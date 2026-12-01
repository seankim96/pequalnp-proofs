"""Check canonical trace weights and replay the OR(2,43) exclusion certificates."""
from pathlib import Path
from itertools import groupby
from math import comb
from collections import Counter
import gzip
import json
from unittest.mock import patch

from order3_case35_point_seven_probes import matching_weight
from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_masked_point_pairs import supply_test
from order3_case35_h19_zero_twelve_certificates import BASE
from order3_case35_h19_or4_44 import prune_sources
from order3_case35_star_preloads import eight_paid_floor


def linear(k, drop_one=False):
    return max(0, 4 * k - (216 if drop_one else 140))


def histogram(matched, paired_exempt, free_exempt):
    # One implication pair admits 00, 10 and 11. Its root therefore
    # contributes the weight polynomial 1+2x, or 3 when exempt.
    pairs = matched - paired_exempt
    free = 8 - 2 * matched - free_exempt
    result = Counter()
    for i in range(pairs + 1):
        for j in range(free + 1):
            result[i + j] += (3 ** paired_exempt * 2 ** free_exempt *
                              comb(pairs, i) * 2 ** i * comb(free, j))
    return result


def profile_check():
    for drop in (False, True):
        profiles = {}
        for c in range(3):
            keep = 255 ^ sum(1 << (i + 2) for i in range(c))
            words = [w for w in range(256) if all(
                not (w >> (i + 2) & 1) or w >> i & 1 for i in range(c))]
            for r in ([i for i in range(8) if keep >> i & 1] if drop else [8]):
                exempt_pair = int(r < c)
                exempt_free = int(drop) - exempt_pair
                counts = histogram(c, exempt_pair, exempt_free)
                mask = keep if r == 8 else keep ^ (1 << r)
                assert counts == Counter((w & mask).bit_count() for w in words)
                profiles[c, exempt_pair] = sorted(counts.elements())
        winners = []
        for k in range(129, 257):
            costs = {kind: sum(values[:k]) for kind, values in profiles.items() if len(values) >= k}
            optimum = min(costs.values())
            assert optimum == matching_weight(k, drop)
            winners.append(tuple(sorted(kind for kind, weight in costs.items() if weight == optimum)))
        for kinds, group in groupby(enumerate(winners, start=129), lambda item: item[1]):
            sizes = [k for k, _ in group]
            print('exempt / first k / last k / optimum (edges, exempt paired root)',
                  drop, sizes[0], sizes[-1], kinds)


def main():
    profile_check()
    root = Path(__file__).resolve().parent / 'results'
    family = frontier(root / 'case35-h19-2-43-mask0-postmask-frontier-111.json.gz',
                    'fd1c1bd2500b389309bc3478ea56ca145267c6d57f2142b0b4c611eec1dfb3c8')
    for drop in (False, True):
        equal = []
        for k in range(129, 257):
            bound = linear(k, drop)
            exact = matching_weight(k, drop)
            assert bound <= exact
            if bound == exact:
                equal.append(k)
        assert equal == list(range(129, (171 if drop else 163) + 1))
        print('one root exempt', drop, 'exact interval', equal[0], equal[-1])
    # Equality certificates: include all words of weight below four, then any
    # needed number of weight-four words from this canonical domain.
    for edges, mask in [(0, 255), (1, 250)]:
        words = [w for w in range(256) if not edges or not w & 4 or w & 1]
        weights = sorted((w & mask).bit_count() for w in words)
        low = [v for v in weights if v < 4]
        print('matching edges / mask / light count / light weight / weight-four count',
              edges, mask, len(low), sum(low), weights.count(4))
        for k in range(129, len(low) + weights.count(4) + 1):
            assert sum(weights[:k]) == linear(k, bool(edges))

    # Summarize only the closed checkpoint through session 112.
    histogram = Counter()
    ledgers = 0
    for path in root.glob('*grouped*.jsonl.gz'):
        run = path.name.removesuffix('.jsonl.gz').split('-')[-1]
        if not run.isdigit() or int(run) > 112:
            continue
        with gzip.open(path, 'rt') as stream:
            rows = [json.loads(line) for line in stream]
        simple = [len(row[2]['packs']) for row in rows if len(row) == 5 and row[3] is None]
        if simple:
            ledgers += 1
            histogram.update(simple)
    assert all(linear(k, drop) == matching_weight(k, drop)
               for k in histogram for drop in (False, True))
    print('nonempty archived ledgers / records / range', ledgers, histogram.total(),
          min(histogram), max(histogram))

    # Re-run the existing eight-paid-port checker with only the two affine
    # bounds for its root-weight input. All clique and packing tests still run.
    ledger = root / 'case35-h19-2-43-mask0-grouped-112.jsonl.gz'
    ranks = []
    sizes = []
    with gzip.open(ledger, 'rt') as stream, patch('order3_case35_point_seven_probes.matching_weight', linear):
        for line in stream:
            left, right, cert, extra, original_floor = json.loads(line)
            assert extra is None
            left, right = int(left, 16), int(right, 16)
            pool = prune_sources([*BASE, left, right])
            rows = [j for j, _ in cert['packs']]
            assert all(linear(len(rows), drop) == matching_weight(len(rows), drop)
                       for drop in (False, True))
            floor = eight_paid_floor(pool[:-1], pool[-1], rows, cert['guard'],
                                     dict(cert['packs']), unique_paid_outputs=True)
            assert floor == original_floor and floor > 19
            ranks.append((left, right, floor))
            sizes.append(len(rows))
    covered = supply_test(ranks, 43, 2, 0)
    assert all(covered(p) for group in family for p in group)
    print('replayed floors', sorted(Counter(k for _, _, k in ranks).items()),
          'word counts', min(sizes), max(sizes))
    stronger = supply_test([entry for entry in ranks if entry[2] >= 21], 43, 2, 0)
    print('products covered at floor 21: independent / dependent / union',
          *(sum(map(stronger, group)) for group in [*family, set.union(*family)]))
    print('distinct candidates covered', len(set.union(*family)))


if __name__ == '__main__':
    main()
