"""Replay the five-OR tree with exact cover solvers on enlarged pivot banks."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import gzip
from itertools import combinations_with_replacement
import json
from pathlib import Path

from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_h19_masked_point_pairs import prefix_sources


BASE = prefix_sources()
SUPPORTS = [{wire & FLAGS for wire in BASE if not (wire >> (52 + row)) & 1}
            for row in range(468)]
BASE_COST = [cover_solver(BASE, row)(FLAGS) for row in range(468)]
ROW_ORDER = sorted(range(468), key=BASE_COST.__getitem__, reverse=True)


@lru_cache(maxsize=1024)
def augmented(row, extras):
    # Project precisely the wires false at this pivot onto the positive flags.
    # Their other negative bits do not enter this set-cover problem.
    return cover_solver(list(SUPPORTS[row]) + list(extras), 0)


def terms_with(wires):
    terms = set()
    for wire in wires:
        terms.update([wire] + [w & wire for w in terms])
    return {w for w in terms if w & FLAGS}


def next_columns(path, terms, cap):
    operands = terms
    tests = []
    candidates = None
    for row in ROW_ORDER:
        if BASE_COST[row] <= cap:
            break
        bit = 1 << (row + 52)
        extras = frozenset(w & FLAGS for w in path if not w & bit)
        solve = augmented(row, extras)
        cost = solve(FLAGS)
        if cost > cap + 1:
            return set()
        if cost == cap + 1:
            tests.append(solve)
            operands = {w for w in operands if not w & bit}
            if candidates is not None:
                candidates = {w for w in candidates if not w & bit and solve(FLAGS & ~w) < cap}
                if not candidates:
                    return set()
            elif 2 <= len(operands) <= 28:
                candidates = {a | b for a, b in combinations_with_replacement(operands, 2)}
                for test in tests:
                    candidates = {w for w in candidates if test(FLAGS & ~w) < cap}
                    if not candidates:
                        return set()
            if len(operands) < 2:
                # A repeated operand, like every individual conjunction,
                # is dominated here by an existing pivot-false generator.
                return set()
    if candidates is not None:
        return candidates
    if not tests:
        raise ValueError("missing tight pivot")
    candidates = {a | b for a, b in combinations_with_replacement(operands, 2)}
    for solve in tests:
        candidates = {w for w in candidates if solve(FLAGS & ~w) < cap}
        if not candidates:
            break
    return candidates


def replay(job):
    first, expected, tails = job
    avail = terms_with(BASE + [first])
    frontier = {(first,): avail}
    for index, cap in enumerate((17, 16, 15, 14)):
        following = {}
        for path, terms in frontier.items():
            for w in next_columns(path, terms, cap):
                following[path + (w,)] = terms | {w} | {v & w for v in terms if v & w & FLAGS}
        if len(following) != expected[index]:
            raise ValueError((hex(first), cap, len(following), expected[index]))
        if cap == 15 and {p[1:] for p in following} != tails:
            raise ValueError("four-OR survivor sets differ")
        frontier = following
    return expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    args = parser.parse_args()
    data = json.loads(gzip.decompress(args.archive.read_bytes()))
    columns = [int(s, 16) for s in data["columns"]]
    jobs = [(columns[i], counts + [0], {tuple(columns[j] for j in p) for p in paths})
            for i, counts, paths in data["branches"]]
    if next_columns((), terms_with(BASE), 18) != {v for v, _, _ in jobs}:
        raise ValueError("first OR columns differ")
    stop = len(jobs) if args.stop is None else args.stop
    if not (0 <= args.start < stop <= len(jobs)):
        raise ValueError("invalid branch interval")
    jobs = jobs[args.start:stop]
    print("checking ordered first columns [start,stop)", args.start, stop, flush=True)
    with ProcessPoolExecutor(max_workers=4) as pool:
        totals = [0] * 4
        for n, counts in enumerate(pool.map(replay, jobs), 1):
            totals = [a + b for a, b in zip(totals, counts)]
            if n % 50 == 0 or n == len(jobs):
                print("verified first columns / further prefix counts", n, totals, flush=True)
