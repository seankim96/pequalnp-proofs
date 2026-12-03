"""Necessary simultaneous cover at rows where every remaining OR must be false."""
from functools import lru_cache
from order3_case35_initial_cover import FLAGS, cover_solver


def canonical_cover(operands):
    return cover_solver({w & FLAGS for w in operands}, 0)


def initial_supports(bank, pivots):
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
    return supports


def direct_cover(bank, pivots):
    return support_cover(initial_supports(bank, pivots))


def factorized_solver(base):
    # Reuse old-bank conjunction supports for identical residual pivot sets.
    @lru_cache(maxsize=512)
    def old(rows):
        return initial_supports(base, rows)

    def solve(path, pivots):
        products = {(FLAGS, tuple(pivots))}
        for wire in path:
            products |= {(flags & wire, tuple(r for r in rows if wire >> (52 + r) & 1))
                         for flags, rows in products}
        supports = {flags & term for flags, rows in products for term in old(rows)}
        return support_cover(supports)

    return solve


def support_cover(supports):
    by_flag = [[s for s in supports if s >> i & 1] for i in range(52)]

    @lru_cache(None)
    def minimum(mask):
        if not mask:
            return 0
        # Choosing any uncovered flag is exact: one selected set must cover it.
        bit = (mask & -mask).bit_length() - 1
        return 1 + min((minimum(mask & ~s) for s in by_flag[bit]), default=float("inf"))

    return minimum
