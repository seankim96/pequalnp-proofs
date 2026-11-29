"""Check which individually replayed pools are necessary for this sixth-AND frontier."""
import gzip
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_h19_masked_point_pairs import prefix_sources

ROOT = Path(__file__).with_name("results")
POSITIVE = (1 << 52) - 1
FRONTIER_DIGEST = "86b66adc82d2322b538c96ada8d934828a1be777d0ecea3e00f7772a17c01d5c"


def dominates(donor, target):
    return ((target & ~donor & POSITIVE) == 0 and ((donor & ~target) >> 52) == 0)


def main():
    independent, dependent = frontier(
        ROOT / "case35-h19-43-44-mask0-postmask-frontier-78.json.gz", FRONTIER_DIGEST)
    products = sorted(independent | dependent)
    wires = prefix_sources()
    guard = wires[32]
    known = set(wires) | {wires[43] | wires[44]}
    free = known | {w & guard for w in known}
    eligible = [set() for _ in products]

    path = ROOT / "case35-h19-43-44-mask0-grouped-79.jsonl.gz"
    with gzip.open(path, "rt") as stream:
        for number, line in enumerate(stream, 1):
            a, b, floor = verify(json.loads(line))
            extra = (a, b, a & guard, b & guard)
            if floor < 20 or not any(dominates(w, wires[43]) for w in extra):
                continue
            donors = free.union(extra)
            for target, group in zip(products, eligible):
                if any(dominates(w, target) for w in donors):
                    group.add(number)

    # A product with only one eligible certificate forces that certificate.
    forced = set().union(*(group for group in eligible if len(group) == 1))
    if not all(forced & group for group in eligible):
        raise ValueError("the forced certificates do not cover the entire frontier")
    print("products, certificates, exact minimum in this ledger", len(products), number, len(forced))
    print("redundant one-based certificate lines", sorted(set(range(1, number + 1)) - forced))


if __name__ == "__main__":
    main()
