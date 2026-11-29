"""Extract and independently re-enumerate residual sixth-AND product families."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
from itertools import repeat
import json
from pathlib import Path

from order3_case35_h19_extend_census import raw_pool_keys
from order3_case35_h19_masked_point_pairs import frontier_bytes, point_row
from order3_case35_h19_raw_frontier_index import remaining
from order3_case35_h19_zero_twelve_certificates import maximal


def fresh_frontier(full_ranks, pair):
    _, raw = point_row(full_ranks, *pair)
    return raw


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("sha256")
    parser.add_argument("--omit-pair", nargs=2, type=int, action="append", default=[])
    parser.add_argument("--only-pair", nargs=2, type=int)
    parser.add_argument("--include-independent", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    raw = gzip.decompress(args.archive.read_bytes())
    if sha256(raw).hexdigest() != args.sha256:
        raise ValueError("unexpected starting archive")
    ranks = [(int(a, 16), int(b, 16), k) for a, b, k in json.loads(raw)]
    omitted = set(map(tuple, args.omit_pair))
    rows = [(i, j, left, dep) for _, i, j, left, dep in remaining(ranks)
            if (i, j) not in omitted and (args.only_pair is None or [i, j] == args.only_pair)]
    if args.only_pair and not rows:
        parser.error("requested an absent or already closed pair")
    if args.fresh:
        full_ranks = raw_pool_keys() + ranks
        with ProcessPoolExecutor(max_workers=3) as pool:
            for (_, _, left, dep), data in zip(rows, pool.map(fresh_frontier, repeat(full_ranks), [r[:2] for r in rows])):
                if data != frontier_bytes(left, dep):
                    raise ValueError("fresh independent/dependent enumeration differs")
    for i, j, left, dep in rows:
        print((i, j), len(left), len(dep), len(left | dep))
    all_left = set().union(*(l for _, _, l, _ in rows)) if args.include_independent else set()
    all_dep = set().union(*(d for _, _, _, d in rows))
    data = frontier_bytes(all_left, all_dep)
    print("selected pairs / dependent occurrences / dependent products / retained maximal / digest",
          len(rows), sum(len(d) for _, _, _, d in rows), len(all_dep),
          len(maximal(all_left | all_dep)), sha256(data).hexdigest())
    if args.output:
        args.output.write_bytes(gzip.compress(data, mtime=0))
