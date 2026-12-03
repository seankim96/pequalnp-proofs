"""Replay the remaining 18-OR search by direct conjunction and set-cover enumeration."""
import argparse
import gzip
import json
from functools import partial, reduce
from itertools import combinations_with_replacement
from multiprocessing import Pool
from operator import and_
from pathlib import Path

from order3_case35_delayed_or_cover import add_generator
from order3_case35_first_or_envelopes import dominates
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_grant_search import maximal


def direct_children(path, *, base, terms, pivots, cap, joint=False, row_solver=None, joint_solver=None):
    bank = base + path
    tight = []
    for row in pivots:
        solve = cover_solver(bank, row) if row_solver is None else row_solver(path, row)
        size = solve(FLAGS)
        if size > cap + 1:
            return 0, []
        if size > cap:
            tight.append((row, solve))

    bounds = [solve for _, solve in tight]
    if joint and len(tight) >= 2:
        from order3_case35_joint_pivots import direct_cover
        rows = [r for r, _ in tight]
        together = direct_cover(bank, rows) if joint_solver is None else joint_solver(path, rows)
        if together(FLAGS) > cap + 1:
            return 0, []
        bounds.append(together)
    # Shrinking a cover by one at a tight pivot requires both operands to
    # contribute a positive flag. Terms with no flags can be omitted.
    for wire in path:
        terms = add_generator(terms, wire)
    # With no tight pivot, zero-support operands must also be represented.
    # The meet of the whole bank is a legal term and dominates every such
    # operand: it adds no true negative and has all of its (empty) positives.
    if not tight and bank:
        terms = terms | {reduce(and_, bank)}
    forbidden = sum(1 << (52 + row) for row, _ in tight)
    operands = [w for w in terms if not w & forbidden]
    live = {a | b for a, b in combinations_with_replacement(operands, 2)}
    for solve in bounds:
        live = {w for w in live if solve(FLAGS & ~w) < cap}
        if not live:
            break
    maxima = maximal(live)
    assert all(any(dominates(v, w) for v in maxima) for w in live)
    return len(live), [tuple(sorted((*path, w))) for w in maxima]


def replay(index, depth, archive, workers, rows=range(468)):
    grants = json.loads(gzip.decompress(archive.read_bytes()))
    base = (*parent_pool(), int(grants[index], 16))
    if not replay_bank(base, depth, workers, rows):
        raise ValueError("search remains open")


def replay_bank(base, depth, workers, rows=range(468)):
    mask = FLAGS | sum(1 << (52 + r) for r in rows)
    base = tuple(w & mask for w in base)
    sizes = {r: cover_solver(base, r)(FLAGS) for r in rows}
    assert max(sizes.values()) > depth
    terms = set()
    for w in base:
        terms = add_generator(terms, w)
    banks = {()}
    with Pool(workers) as pool:
        for level in range(1, depth + 1):
            cap = 19 - level
            # Adding generators cannot increase a cover size.
            pivots = [r for r, size in sizes.items() if size > cap]
            children = partial(direct_children, base=base, terms=terms, pivots=pivots, cap=cap)
            following = set()
            total = 0
            for count, states in pool.imap_unordered(children, banks, chunksize=16):
                total += count
                following.update(states)
            print("depth / parent banks / raw admissible extensions / maximal successor banks",
                  level, len(banks), total, len(following), flush=True)
            if not following:
                return True
            banks = following
    return False


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("index", type=int)
    ap.add_argument("--depth", type=int, default=5)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--archive", type=Path,
                    default=Path("research/results/case35-first-or-envelopes-160.json.gz"))
    ap.add_argument("--rows", type=int, nargs="+", choices=range(468), metavar="0..467")
    args = ap.parse_args()
    replay(args.index, args.depth, args.archive, args.workers, sorted(set(args.rows)) if args.rows else range(468))
