"""Check fixed donor substitutions on every original test row for OR(14,43)."""
from collections import Counter
import gzip
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_signed_witness_table import BASE, POS, supplies

ROOT = Path(__file__).resolve().parent / 'results'
STEM = 'case35-h19-14-43-mask0-'
DIGEST = 'cadc1ee2002f9741a575db0f6ea6a0612e7b3b578265b7320b84b9b8d19b0ea9'


def main():
    independent, dependent = frontier(ROOT / (STEM + 'postmask-frontier-134.json.gz'), DIGEST)
    records = []
    for mode in ('grouped', 'weighted'):
        with gzip.open(ROOT / (STEM + mode + '-135.jsonl.gz')) as stream:
            records.extend(verify(json.loads(line)) for line in stream)
    guard = BASE[32]
    anchor = BASE[3] & BASE[15]
    floors = Counter()
    for product in independent | dependent:
        eligible = [(k, a, b) for a, b, k in records
                    if all(any(supplies(w, t, guard) for w in (a, b)) for t in (anchor, product))]
        floor, a, b = max(eligible)
        def read(target):
            return next(w for w in (a, b, a & guard, b & guard)
                        if w & target & POS == target & POS and w >> 52 == (w & target) >> 52)
        x, y = read(anchor), read(product)
        # Interpret rows separately, independently of the packed-column subset tests.
        for i in range(520):
            source = [(v >> i) & 1 for v in (anchor, product)]
            dest = [(v >> i) & 1 for v in (x, y)]
            if i >= 52:
                source, dest = dest, source
            if any(s > d for s, d in zip(source, dest)):
                raise ValueError((product, i))
        floors[floor] += 1
    print('records / distinct products / signed row comparisons', len(records), floors.total(), 520*floors.total())
    print('best replayed suffix OR floors', sorted(floors.items()))


if __name__ == '__main__':
    main()
