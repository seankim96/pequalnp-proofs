"""Omit positive flags and screen every first OR supplied by the projected prefix."""
import argparse
from functools import reduce
import gzip
import json
from operator import and_
from pathlib import Path

from order3_case35_grant_replay import replay_bank
from order3_case35_grant_search import screen
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver


def run(omitted, depth, direct, archive, workers, rank_count):
    if not 0 <= omitted < FLAGS:
        raise ValueError("keep at least one of the 52 positive flags")
    keep = FLAGS ^ omitted
    duplicate = keep & -keep

    def project(w):
        # The cover engine expects 52 positions. Duplicating a retained
        # row introduces no new constraint, including in later gates.
        return (w & ~omitted) | (omitted if w & duplicate else 0)

    bank = tuple(map(project, parent_pool())) + (0,)
    rows = list(range(468))
    if rank_count < len(rows):
        rows = sorted(sorted(rows, key=lambda r: (-cover_solver(bank, r)(FLAGS), r))[:rank_count])
    negative_mask = sum(1 << (52 + r) for r in rows)
    targets = json.loads(gzip.decompress(archive.read_bytes()))
    ids = []
    for i, h in enumerate(targets):
        w = project(int(h, 16))
        pos = w & FLAGS
        factors = [v for v in bank if v & pos == pos]
        if factors and not (reduce(and_, factors) & ~w & negative_mask):
            ids.append(i)
    print(json.dumps(dict(omitted=omitted, rows=rows, supplied=ids)), flush=True)
    if direct:
        closed = replay_bank(bank, depth, workers, rows)
    else:
        closed = not screen(bank, rows, 18, depth)
    print("EXCLUDED" if closed else "OPEN", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("omitted", type=lambda s: int(s, 0))
    ap.add_argument("--depth", type=int, default=5, choices=range(1, 19))
    ap.add_argument("--direct", action="store_true")
    ap.add_argument("--archive", type=Path,
                    default=Path("research/results/case35-first-or-envelopes-160.json.gz"))
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--rank-count", type=int, default=468, choices=range(1, 469), metavar="1..468")
    args = ap.parse_args()
    run(args.omitted, args.depth, args.direct, args.archive, args.workers, args.rank_count)
