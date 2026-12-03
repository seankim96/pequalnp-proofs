"""Screen the first four ORs following case 35's AND(3,15), OR(12,42)."""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from itertools import combinations_with_replacement

from order3_case35_delayed_or_cover import add_generator, children, prefix_sources
from order3_case35_initial_cover import FLAGS, cover_solver


BASE = prefix_sources()
INITIAL = set()
for wire in BASE:
    INITIAL = add_generator(INITIAL, wire)
SOLVERS = [cover_solver(BASE, row) for row in range(468)]
COSTS = [solve(FLAGS) for solve in SOLVERS]


def cached_children(path, terms, cap):
    """Expand over subsets of the previous pivot-false OR outputs in a cover."""
    constraints = []
    forbidden = 0
    for row, base_cost in enumerate(COSTS):
        if base_cost <= cap:
            continue
        solve = SOLVERS[row]
        bit = 1 << (52 + row)
        subsets = [(0, 0)]
        for wire in path:
            if not wire & bit:
                subsets += [(mask | (wire & FLAGS), used + 1) for mask, used in subsets]
        cost = min(used + solve(FLAGS & ~mask) for mask, used in subsets)
        if cost > cap + 1:
            return set()
        if cost > cap:
            constraints.append((solve, subsets))
            forbidden |= bit
    if not constraints:
        raise ValueError("no tight pivot for the positive-support operand filter")
    eligible = [wire for wire in terms if not wire & forbidden]
    choices = {a | b for a, b in combinations_with_replacement(eligible, 2)}
    for solve, subsets in constraints:
        choices = {w for w in choices
                   if any(used + solve(FLAGS & ~(mask | w)) < cap for mask, used in subsets)}
        if not choices:
            break
    return choices


def screen_branch(job):
    first, direct = job
    frontier = {(first,): add_generator(INITIAL, first)}
    counts = []
    for cap in (17, 16, 15):
        following = {}
        for path, available in frontier.items():
            choices = (children(BASE + list(path), available, cap) if direct
                       else cached_children(path, available, cap))
            for out in choices:
                following[path + (out,)] = add_generator(available, out)
        counts.append(len(following))
        frontier = following
    return dict(first=hex(first), counts=counts,
                remaining=[list(map(hex, p[1:])) for p in sorted(frontier)])


def main(args):
    firsts = sorted(children(BASE, INITIAL, 18))
    if not (0 <= args.start < args.stop <= len(firsts)):
        raise ValueError("range outside sorted surviving first ORs")
    with ProcessPoolExecutor(max_workers=args.workers) as pool, args.output.open("x") as f:
        jobs = ((first, args.direct) for first in firsts[args.start:args.stop])
        for row in pool.map(screen_branch, jobs, chunksize=1):
            print(json.dumps(row, separators=(",", ":")), file=f, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--direct", action="store_true", help="rebuild each enlarged bank cover")
    main(parser.parse_args())
