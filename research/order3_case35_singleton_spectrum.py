"""Compute exact native OR optima for every second grant and each single-negative projection."""
from collections import Counter
from hashlib import sha256
from itertools import combinations

from order3_case35_initial_cover import FLAGS, cover_solver


def spectrum(bank, choices, replay=False):
    # The general Lean recurrence charges a used pivot-false auxiliary wire once.
    maximum = bytearray(len(choices))
    histogram = Counter()
    digest = sha256()
    excluded_by = {}
    for n in range(468):
        old = cover_solver(bank, n)
        base = old(FLAGS)
        pivot = 1 << (52 + n)
        costs = bytearray()
        for w in choices:
            terms = base if w & pivot else min(base, 1 + old(FLAGS & ~w))
            costs.append(terms - 1)
        digest.update(costs)
        histogram.update(costs)
        if replay:
            # A direct solver on the full extended bank, one representative per
            # distinct auxiliary support on this projection.
            checked = set()
            for i, w in enumerate(choices):
                support = (w & FLAGS) if not w & pivot else 0
                if support not in checked:
                    checked.add(support)
                    assert cover_solver((*bank, w), n)(FLAGS) == costs[i] + 1
        for i, cost in enumerate(costs):
            maximum[i] = max(maximum[i], cost)
        rejected = {i for i, v in enumerate(costs) if v > 17}
        if rejected:
            excluded_by[n] = rejected

    union = set().union(*excluded_by.values())
    # No pivot with a starting cost below 19 terms can reject a rank.
    smallest = next(group for size in range(len(excluded_by) + 1)
                    for group in combinations(excluded_by, size)
                    if set().union(*(excluded_by[n] for n in group)) == union)
    return dict(matrix_shape=[468,len(choices)], row_major_uint8_sha256=digest.hexdigest(),
                single_or_histogram={str(k):v for k,v in sorted(histogram.items())},
                worst_pivot_histogram={str(k):v for k,v in sorted(Counter(maximum).items())},
                excluded_by={str(n):len(group) for n,group in excluded_by.items()},
                smallest_pivot_cover=list(smallest),
                passing_all_singletons=[i for i in range(len(choices)) if i not in union])


def compact_exclusions(bank, choices, rows):
    """Rebuild each necessary test from the six indicated negatives and all positives."""
    from order3_case35_joint_pivots import direct_cover

    original = {n: cover_solver(bank, n) for n in rows}
    singles, joints, remaining = 0, 0, []
    for rank, w in enumerate(choices):
        costs = {}
        for n, solve in original.items():
            terms = solve(FLAGS)
            if not (w >> (52+n) & 1):
                terms = min(terms, 1 + solve(FLAGS & ~w))
            costs[n] = terms
        if max(costs.values()) > 18:
            singles += 1
            continue
        tight = [n for n, terms in costs.items() if terms == 18]
        if tight and direct_cover((*bank, w), tight)(FLAGS) > 18:
            joints += 1
        else:
            remaining.append(rank)
    return dict(single=singles, joint=joints, remaining=remaining)
