"""Classify a slice of the remaining representatives and replay every exclusion."""
import argparse
from contextlib import redirect_stdout
from functools import lru_cache, partial
import gzip
from hashlib import sha256
from io import StringIO
import json
from multiprocessing import Pool
from pathlib import Path
import signal

from order3_case35_delayed_or_cover import add_generator
from order3_case35_grant_replay import direct_children
from order3_case35_grant_search import screen
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_joint_pivots import factorized_solver
from order3_case35_initial_cover import FLAGS, cover_solver


def timeout_handler(_signal, _frame):
    raise TimeoutError


def replay(bank, depth, joint=False, factorize=True, *, ors=18, rows=range(468), residual_rows=False):
    sizes = {r: cover_solver(bank, r)(FLAGS) for r in rows}
    assert max(sizes.values()) > depth
    terms = set()
    for w in bank:
        terms = add_generator(terms, w)
    # A row sees only the positive supports of the path wires false there.
    # Cache that exact subproblem across banks. Limit retention per grant.
    @lru_cache(maxsize=768)
    def enlarged(row, extra):
        return cover_solver((*bank, *extra), row)

    @lru_cache(None)
    def original(row):
        return cover_solver(bank, row)

    @lru_cache(maxsize=1024)
    def options(row, extra):
        # Each extra pivot-false wire can be omitted or taken once. Ordinary
        # wires then cover precisely the residual positive flags.
        if not extra:
            return original(row)
        tail = options(row, extra[1:])
        head = extra[0]
        return lambda flags: min(tail(flags), 1 + tail(flags & ~head))

    def row_solver(path, row):
        extra = tuple(sorted({w & FLAGS for w in path if not (w >> (52 + row)) & 1}))
        return options(row, extra) if residual_rows else enlarged(row, extra)

    joint_solver = factorized_solver(bank) if joint and factorize else None
    current = {()}
    history = []
    for level in range(1, depth + 1):
        cap = ors + 1 - level
        pivots = [r for r, size in sizes.items() if size > cap]
        following = set()
        for path in current:
            _, states = direct_children(path, base=bank, terms=terms, pivots=pivots, cap=cap, joint=joint,
                                        row_solver=row_solver, joint_solver=joint_solver)
            following.update(states)
        history.append(len(following))
        if not following:
            break
        current = following
    return history


def classify(item, seconds, depth, joint=False, factorize=True):
    i, word = item
    bank = (*parent_pool(), word)
    result = dict(index=i)
    signal.signal(signal.SIGALRM, timeout_handler)
    try:
        signal.alarm(seconds)
        out = StringIO()
        with redirect_stdout(out):
            frontier = screen(bank, list(range(468)), 18, depth, joint=joint)
        result["cover"], *counts = [int(s.split()[-1]) for s in out.getvalue().splitlines()]
        result["counts"] = counts
        if frontier:
            result["verdict"] = "OPEN"
        else:
            signal.alarm(seconds)
            result["replay"] = replay(bank, depth, joint=joint, factorize=factorize)
            assert counts == result["replay"] and counts[-1] == 0
            result["verdict"] = "EXCLUDED"
    except TimeoutError:
        result["verdict"] = "UNKNOWN"
    finally:
        signal.alarm(0)
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("parent", type=Path)
    ap.add_argument("--joint", action="store_true", help="use the simultaneous tight-pivot cover bound")
    ap.add_argument("--unfactored-replay", action="store_true",
                    help="enumerate simultaneous covers over the full bank at every node")
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--limit", type=int)
    ap.add_argument("--indices", type=int, nargs="+", help="retry specific remaining representatives")
    ap.add_argument("--seconds", type=int, default=20)
    ap.add_argument("--depth", type=int, choices=range(1, 19), default=4)
    ap.add_argument("--workers", type=int, default=4)
    args = ap.parse_args()
    prior = json.loads(gzip.decompress(args.parent.read_bytes()))
    raw = gzip.decompress(Path(prior["parent_archive"]).read_bytes())
    assert sha256(raw).hexdigest() == prior["parent_inflated_sha256"]
    words = json.loads(raw)
    remaining = prior["remaining_indices"]
    if args.indices is None:
        if args.limit is None:
            ap.error("supply --limit or --indices")
        ids = remaining[args.offset:args.offset + args.limit]
    else:
        ids = sorted(set(args.indices))
        if not set(ids).issubset(remaining):
            ap.error("retry indices must be in the parent frontier")
    jobs = [(i, int(words[i], 16)) for i in ids]
    with Pool(args.workers, maxtasksperchild=8) as pool:
        for row in pool.imap_unordered(partial(classify, seconds=args.seconds, depth=args.depth, joint=args.joint, factorize=not args.unfactored_replay), jobs):
            print(json.dumps(row, separators=(",", ":")), flush=True)
