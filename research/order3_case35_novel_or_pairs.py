"""Check two successive ORs against tight negative-row packings after raw OR(i,j)."""
import argparse
from functools import lru_cache

from order3_case35_first_or import packing as verify
from order3_case35_h19_masked_point_pairs import guard_unions, prefix_sources
from order3_case35_h19_zero_twelve_certificates import POS, packing
from order3_case35_third_column_cover import witnesses


def audit(i, j):
    bank = prefix_sources()
    bank.append(bank[i] | bank[j])
    guard = bank[32]
    tests = []
    for row in range(468):
        masks = {col & POS for col in bank if not (col >> (52 + row)) & 1}
        flags = packing(tuple(sorted(x for x in masks if x.bit_count() > 1)))
        if len(flags) > 18:
            raise ValueError("third OR is already excluded at this pivot")
        if len(flags) == 18:
            tests.append(verify(bank + [x & guard for x in bank], (row, flags)))
    if not tests:
        raise ValueError("no tight pivot for a seventeen-OR budget")

    @lru_cache(None)
    def large(col):
        return all(not (col >> (52 + row)) & 1 and (mask & col).bit_count() >= 2
                   for row, mask in tests)

    layouts = witnesses(bank)
    fourths = sorted(layouts)
    eligible = [y for y in fourths if large(y)]
    base_choices = set(fourths)
    nonparent = 0
    example = None
    total = previous = novel = 0
    with_fifth = set()
    for y in eligible:
        fifths = set(guard_unions([*bank, y]))
        total += len(fifths)
        for z in fifths:
            if not large(z):
                continue
            previous += 1
            # The only new older signals are y and y AND guard. The latter,
            # when false at the pivot, either has support inside y's (if y
            # is false) or inside guard's (if guard is false).
            if any((z & mask) & ~y == 0 for _, mask in tests):
                if z in base_choices and z != y:
                    nonparent += 1
                    row = next(row for row, mask in tests if (z & mask) & ~y == 0)
                    entry = layouts[y], layouts[z], row
                    if example is None or entry < example:
                        example = entry
                continue
            novel += 1
            with_fifth.add(y)
    print("tight negative rows", [row for row, _ in tests])
    print("fourth truth columns / eligible", len(fourths), len(eligible))
    print("ordered pairs after fourth filter / large at both stages / novel at both stages",
          total, previous, novel)
    print("distinct independent pairs rejected despite incomparable parents", nonparent)
    print("example fourth / independent fifth / covering pivot", example)
    print("fourth choices with surviving fifth", len(with_fifth))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("i", type=int, choices=range(45))
    cli.add_argument("j", type=int, choices=range(45))
    args = cli.parse_args()
    audit(args.i, args.j)
