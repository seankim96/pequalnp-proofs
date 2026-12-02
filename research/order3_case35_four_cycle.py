"""Replay length-four OR cycles on tight packings after a raw third OR."""
import argparse
from itertools import permutations

from order3_case35_first_or import packing as verify
from order3_case35_h19_masked_point_pairs import prefix_sources
from order3_case35_h19_zero_twelve_certificates import POS, packing


def audit(i, j):
    bank = prefix_sources()
    bank.append(bank[i] | bank[j])
    guard = bank[32]
    tests = []
    for row in range(468):
        supports = {w & POS for w in bank if not (w >> (52 + row)) & 1}
        flags = packing(tuple(sorted(s for s in supports if s.bit_count() > 1)))
        if len(flags) == 18:
            tests.append(verify(bank + [w & guard for w in bank], (row, flags)))
    if not tests:
        raise ValueError("no tight pivot")
    eligible = [k for k, w in enumerate(bank) if all(
        not (w >> (52 + row)) & 1 and (mask & w).bit_count() == 1 for row, mask in tests)]
    count = 0
    example = None
    for indices in permutations(eligible, 4):
        wires = [bank[k] for k in indices]
        if not all(len({mask & w for w in wires}) == 4 for _, mask in tests):
            continue
        # The first three ORs form a path. The fourth joins the endpoints.
        edges = [w | wires[(k + 1) % 4] for k, w in enumerate(wires)]
        row, mask = tests[0]
        first, last = wires[0] & mask, wires[-1] & mask
        physical = bank + edges
        older = physical[:-1]
        if any(not (w >> (52 + row)) & 1 and w & first and w & last
               for w in older + [w & guard for w in older]):
            raise ValueError("a single older wire already bridges the endpoints")
        union = (edges[0] | edges[2]) & mask
        retained = (mask & ~union) | first
        flags = [p for p in range(52) if (retained >> p) & 1]
        if len(flags) != 15:
            raise ValueError("expected fifteen separated flags")
        verify(physical + [w & guard for w in physical], (row, flags))
        count += 1
        if example is None:
            example = indices, row, flags
    print("tight rows", [row for row, _ in tests])
    print("eligible raw wires / ordered four-cycle layouts excluded", len(eligible), count)
    print("example indices / negative row / fifteen retained flags", example)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("i", type=int, choices=range(45))
    cli.add_argument("j", type=int, choices=range(45))
    args = cli.parse_args()
    audit(args.i, args.j)
