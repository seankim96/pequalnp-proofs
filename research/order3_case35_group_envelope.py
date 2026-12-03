"""Screen an artificial first OR that dominates every grant in a group."""
import argparse
from functools import reduce
import gzip
import json
from operator import and_, or_
from pathlib import Path

from order3_case35_grant_replay import replay_bank
from order3_case35_grant_search import screen
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS


def envelope(grants):
    return (reduce(or_, grants) & FLAGS) | (reduce(and_, grants) & ~FLAGS)


def run(archive, indices, depth, direct, workers):
    words = json.loads(gzip.decompress(archive.read_bytes()))
    bank = (*parent_pool(), envelope([int(words[i], 16) for i in indices]))
    rows = list(range(468))
    closed = replay_bank(bank, depth, workers, rows) if direct else not screen(bank, rows, 18, depth)
    print("EXCLUDED" if closed else "OPEN", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("indices", type=int, nargs="+")
    p.add_argument("--depth", type=int, default=6, choices=range(1, 19))
    p.add_argument("--direct", action="store_true")
    p.add_argument("--workers", type=int, default=1)
    a = p.parse_args()
    run(a.archive, a.indices, a.depth, a.direct, a.workers)
