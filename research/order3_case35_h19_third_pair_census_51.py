"""Recompute the case-35 raw third-OR census using the latest grouped and weighted witnesses."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import verify
from order3_case35_h19_masked_point_pairs import broader_count, frontier_bytes
from order3_case35_h19_sixth_after_third import serialize_pools
from order3_case35_h19_raw_frontier_index import ROOT, remaining
from order3_case35_h19_zero_twelve_certificates import maximal
from order3_case35_rank_checkpoint import load


def summarize(ranks, write_to):
    rows = remaining(ranks)
    closed = set(combinations(range(13), 2)) - {(i, j) for _, i, j, _, _ in rows}
    print("resolved raw pairs", len(closed), "of 78")
    print("third columns, earlier-wire donors, total covered", broader_count(closed))
    if not rows:
        return
    count, i, j, left, right = rows[0]
    raw = frontier_bytes(left, right)
    print("next", (i, j), "independent", len(left), "dependent", len(right),
          "union", count, "maximal", len(maximal(left | right)), "sha256", sha256(raw).hexdigest())
    if write_to:
        path = write_to / f"case35-h19-{i}-{j}-sixth-frontier-51.json.gz"
        if path.exists() and gzip.decompress(path.read_bytes()) != raw:
            path = write_to / f"case35-h19-{i}-{j}-frontier-{sha256(raw).hexdigest()[:12]}-51.json.gz"
        path.write_bytes(gzip.compress(raw, mtime=0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=(3, 1, 11), default=11)
    parser.add_argument("--write-to", type=Path)
    parser.add_argument("--write-ranks", type=Path, help="Write canonical replayed ranks for the next session")
    args = parser.parse_args()
    ranks = load()
    with ProcessPoolExecutor(max_workers=4) as pool:
        for i in (3, 1, 11):
            for kind in ("grouped", "weighted"):
                file = ROOT / f"case35-h19-{i}-12-{kind}-51.jsonl.gz"
                with gzip.open(file, "rt") as ledger:
                    ranks.extend(pool.map(verify, map(json.loads, ledger), chunksize=4))
            if args.through == i:
                break
    summarize(ranks, args.write_to)
    if args.write_ranks:
        data = serialize_pools(ranks)
        args.write_ranks.write_bytes(gzip.compress(data, mtime=0))
        print("checked rank archive", len(ranks), sha256(data).hexdigest())
