"""Enumerate the next OR after arbitrary ANDs using exact pivot-false covers."""
import argparse
from itertools import combinations_with_replacement
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_h19_masked_point_pairs import prefix_sources


def add_generator(terms, wire):
    """Keep the nonempty conjunctions with support on a positive flag."""
    if wire & FLAGS:
        return terms | {wire} | {v & wire for v in terms if v & wire & FLAGS}
    return terms


def children(bank, terms, cap):
    # A conjunction false at a pivot is dominated there by a false generator.
    # Thus granting arbitrary ANDs never improves that pivot's minimum cover.
    tight = []
    for row in range(468):
        solve = cover_solver(bank, row)
        size = solve(FLAGS)
        solve.cache_clear()
        if size > cap + 1:
            return set()
        if size > cap:
            tight.append(row)
    if not tight:
        raise ValueError("need a tight pivot before ignoring zero-support terms")
    # At a tight pivot a cover using a new OR must use that wire. Both
    # operands must be false. If one has no positive flags the OR can be
    # replaced by a false generator dominating the other operand.
    forbidden = sum(1 << (52 + row) for row in tight)
    eligible = [w for w in terms if not w & forbidden]
    candidates = {x | y for x, y in combinations_with_replacement(eligible, 2)}
    for row in tight:
        solve = cover_solver(bank, row)
        candidates = {w for w in candidates if solve(FLAGS & ~w) < cap}
        solve.cache_clear()
        if not candidates:
            break
    return candidates


def run(i, j, depth):
    bank = prefix_sources()
    bank.append(bank[i] | bank[j])
    terms = set()
    for wire in bank:
        terms = add_generator(terms, wire)
    frontier = {(): terms}
    for level in range(depth):
        following = {}
        for path, available in frontier.items():
            for out in children(bank + list(path), available, 17 - level):
                following[path + (out,)] = add_generator(available, out)
        frontier = following
        print("additional ORs / surviving ordered prefixes", level + 1, len(frontier), flush=True)
        if not frontier:
            break
    return frontier


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("i", type=int)
    ap.add_argument("j", type=int)
    ap.add_argument("--depth", type=int, choices=range(1, 18), default=3)
    args = ap.parse_args()
    run(args.i, args.j, args.depth)
