"""Apply the exact row capacity bound to the authenticated (14,42,0) frontier."""
from collections import Counter
import gzip
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_and_or_and import check_record
from order3_case35_signed_witness_table import BASE, supplies

RESULTS = Path(__file__).resolve().parent / 'results'
STEM = 'case35-h19-14-42-mask0-'
DIGEST = '55b9abf12bba2c63ce4c8fe2f1c18be602885804856457e6db7f6163f4058920'


def minimum_exceptions(caps, total, budget):
    # Capacity at r=0, then raise the r largest caps to their full values.
    capacity = sum(min(c, budget) for c in caps)
    for r, c in enumerate(caps):
        if capacity >= total:
            return r
        capacity += max(0, c - budget)
    if capacity < total:
        raise ValueError('certified total exceeds available capacity')
    return len(caps)


def main():
    left, right = frontier(RESULTS / (STEM + 'postmask-frontier-132.json.gz'), DIGEST)
    matches = {p: [] for p in left | right}
    count = 0
    for mode in ('grouped', 'weighted'):
        with gzip.open(RESULTS / (STEM + mode + '-133.jsonl.gz')) as stream:
            for line in stream:
                a, b, cert, extra, recorded = json.loads(line)
                x, y, floor, k, width, trace, _ = check_record(
                    (int(a, 16), int(b, 16), cert, extra), with_profile=True)
                caps = sorted((len(flags) + 16 for _, flags in cert['packs']), reverse=True)
                if len(caps) != k or recorded != floor:
                    raise ValueError('rank or row count mismatch')
                bounds = tuple(minimum_exceptions(caps, width + trace, budget)
                               for budget in (20, 21, 22))
                def hit(p):
                    return any(supplies(w, p, BASE[32]) for w in (x, y))
                if floor < 20 or not hit(BASE[3] & BASE[15]):
                    raise ValueError('ineligible certificate')
                for product, hits in matches.items():
                    if hit(product):
                        hits.append((floor, *bounds))
                count += 1
    best = [tuple(map(max, zip(*hits))) for hits in matches.values() if hits]
    print('records / independent / dependent / union / covered', count, len(left),
          len(right), len(matches), len(best))
    for i, label in enumerate(('suffix OR floor', 'rows above 20', 'rows above 21', 'rows above 22')):
        print(label, sorted(Counter(row[i] for row in best).items()))
    if len(best) != len(matches):
        print('uncovered', len(matches)-len(best))


if __name__ == '__main__':
    main()
