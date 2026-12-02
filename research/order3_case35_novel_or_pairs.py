"""Check two successive ORs against tight negative-row packings after raw OR(i,j)."""
import argparse
from functools import lru_cache

from order3_case35_first_or import packing as verify
from order3_case35_h19_masked_point_pairs import guard_unions, prefix_sources
from order3_case35_h19_zero_twelve_certificates import POS, packing
from order3_case35_third_column_cover import witnesses


def sixth_bridge(bank, tests, y, z):
    """Check raw OR(y, bank[k]) for each physical k after independent y and z."""
    passed = blocked = 0
    example = None
    for k, v in enumerate(bank):
        q = y | v
        # y and z are false on all the tight pivots. Older bank wires
        # and their free guard masks have at most singleton false support.
        if any((v >> (52 + row)) & 1 or not (mask & v & ~y) or not (mask & q & ~z)
               for row, mask in tests):
            continue
        passed += 1
        for row, mask in tests:
            if mask & z & y and mask & z & v:
                if mask & y & v:
                    raise ValueError("unexpected overlap of the sixth OR operands")
                blocked += 1
                if example is None:
                    example = (k, row)
                break
    return passed, blocked, example


def audit(i, j, check_sixth=False):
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
    base_reads = set(bank) | {w & guard for w in bank}

    @lru_cache(None)
    def unions_with_base(w):
        return {q for v in base_reads for a in (w, w & guard) if large(q := a | v)}

    def sixth_columns(y, z):
        cross = {q for a in (y, y & guard) for b in (z, z & guard) if large(q := a | b)}
        repeated = {w for w in (y, z, y & guard, z & guard) if large(w)}
        return set(eligible) | unions_with_base(y) | unions_with_base(z) | cross | repeated

    nonparent = 0
    example = None
    total = previous = novel = 0
    sixth_passed = sixth_blocked = 0
    all_large = all_novel = all_bridged = 0
    sixth_example = None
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
            if check_sixth:
                candidates = sixth_columns(y, z)
                if novel == 1 or novel % 512 == 0:
                    full = {q for q in guard_unions([*bank, y, z]) if large(q)}
                    if candidates != full:
                        raise ValueError("expanded sixth-column bank differs from exhaustive enumeration")
                all_large += len(candidates)
                for q in candidates:
                    if any(not (q & mask & ~y) or not (q & mask & ~z) for _, mask in tests):
                        continue
                    all_novel += 1
                    # At one pivot, overlapping old wires y,z can be joined
                    # by an auxiliary OR with zero charge. Its union then
                    # witnesses zero charge for a sixth OR inside that union.
                    for row, mask in tests:
                        connected = mask & (y | z)
                        if not (mask & y & z) or mask & q & ~connected:
                            continue
                        # Independently replay a packing on the actual enlarged bank.
                        # Retain one flag in this component and all flags outside it.
                        retained = (mask & ~connected) | (connected & -connected)
                        flags = [p for p in range(52) if retained >> p & 1]
                        if len(flags) < 16:
                            raise ValueError("post-sixth packing does not exceed fourteen ORs")
                        physical = [*bank, y, z, q]
                        verify(physical + [w & guard for w in physical], (row, flags))
                        all_bridged += 1
                        break
            if check_sixth and z in base_choices:
                passed, blocked, hit = sixth_bridge(bank, tests, y, z)
                sixth_passed += passed
                sixth_blocked += blocked
                if hit is not None:
                    entry = layouts[y], layouts[z], *hit
                    if sixth_example is None or entry < sixth_example:
                        sixth_example = entry
    print("tight negative rows", [row for row, _ in tests])
    print("fourth truth columns / eligible", len(fourths), len(eligible))
    print("ordered pairs after fourth filter / large at both stages / novel at both stages",
          total, previous, novel)
    print("distinct independent pairs rejected despite incomparable parents", nonparent)
    print("example fourth / independent fifth / covering pivot", example)
    print("fourth choices with surviving fifth", len(with_fifth))
    if check_sixth:
        print("all sixth OR truth-column triples large / novel / virtual-bridge exclusions / remaining",
              all_large, all_novel, all_bridged, all_novel - all_bridged)
        print("sixth OR(y,older) novel layouts / bridged / remaining",
              sixth_passed, sixth_blocked, sixth_passed - sixth_blocked)
        print("bridge example fourth / independent fifth / sixth partner / negative row",
              sixth_example)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("i", type=int, choices=range(45))
    cli.add_argument("j", type=int, choices=range(45))
    cli.add_argument("--sixth-bridge", action="store_true", help="audit sixth OR truth columns and replay packings for bridge exclusions")
    args = cli.parse_args()
    audit(args.i, args.j, args.sixth_bridge)
