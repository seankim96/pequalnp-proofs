"""Bounded two-implementation frontier search after two paid ORs."""
import argparse
from contextlib import redirect_stdout
import gzip
from io import StringIO
import json
from pathlib import Path
import signal

from order3_case35_first_or_batch import replay, timeout_handler
from order3_case35_grant_search import screen
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_rank3_third_or import unions


def classify(rank, width, depth, seconds):
    b = tuple(parent_pool())
    base = (*b, b[28] | b[34])
    words = unions(set(base) | {w & b[32] for w in base})
    bank = (*base, words[rank])
    rows = sorted(sorted(range(468), key=lambda r: -cover_solver(bank,r)(FLAGS))[:width])
    mask = FLAGS | sum(1 << (52+r) for r in rows)
    bank = [w & mask for w in bank]
    rec = dict(rank=rank, rows=rows, depth=depth, seconds_per_phase=seconds,
               residual_ors=18, verdict="UNKNOWN", phase="search")
    signal.signal(signal.SIGALRM, timeout_handler)
    try:
        signal.alarm(seconds)
        out = StringIO()
        with redirect_stdout(out):
            frontier = screen(bank, rows, 18, depth, joint=True)
        rec["cover"], *rec["counts"] = [int(s.split()[-1]) for s in out.getvalue().splitlines()]
        if frontier:
            rec["verdict"] = "OPEN_AT_DEPTH"
        else:
            rec["phase"] = "raw_replay"
            signal.alarm(seconds)
            rec["replay"] = replay(bank, depth, joint=True, factorize=False, ors=18, rows=rows)
            assert rec["counts"] == rec["replay"] and rec["replay"][-1] == 0
            rec["verdict"] = "EXCLUDED"
    except TimeoutError:
        rec["reason"] = "timeout"
    finally:
        signal.alarm(0)
    return rec


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("rank", type=int)
    ap.add_argument("--width", type=int, default=10)
    ap.add_argument("--depth", type=int, default=4)
    ap.add_argument("--seconds", type=int, default=45)
    args = ap.parse_args()
    prior = json.loads(gzip.decompress(Path("research/results/case35-twenty-or-joint-197.json.gz").read_bytes()))
    assert args.rank in prior["remaining_indices"]
    print(json.dumps(classify(args.rank, args.width, args.depth, args.seconds)))
