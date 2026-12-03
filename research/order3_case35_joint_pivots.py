"""Necessary simultaneous cover at rows where every remaining OR must be false."""
from functools import lru_cache
from order3_case35_initial_cover import FLAGS, cover_solver


def canonical_cover(operands):
    return cover_solver({w & FLAGS for w in operands}, 0)


def direct_cover(bank, pivots):
    # A conjunction false on every pivot contains a false factor for each.
    # Independently intersect one such factor per row, keeping maximal flag sets.
    supports = {FLAGS}
    for row in pivots:
        false = {w & FLAGS for w in bank if not (w >> (52 + row)) & 1}
        candidates = {a & b for a in supports for b in false}
        supports = set()
        for mask in sorted(candidates, key=int.bit_count, reverse=True):
            if mask and not any(mask & s == mask for s in supports):
                supports.add(mask)
    by_flag = [[s for s in supports if s >> i & 1] for i in range(52)]

    @lru_cache(None)
    def minimum(mask):
        if not mask:
            return 0
        # Choosing any uncovered flag is exact: one selected set must cover it.
        bit = (mask & -mask).bit_length() - 1
        return 1 + min((minimum(mask & ~s) for s in by_flag[bit]), default=float("inf"))

    return minimum
