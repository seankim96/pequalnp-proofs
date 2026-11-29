"""Replay new grouped/weighted floors and derive the succeeding raw OR frontier."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import verify
from order3_case35_h19_masked_point_pairs import broader_count, frontier_bytes
from order3_case35_h19_raw_frontier_index import ROOT, remaining
from order3_case35_h19_sixth_after_third import serialize_pools
from order3_case35_h19_zero_twelve_certificates import maximal


def raw_pool_keys():
    from order3_case35_h19_masked_point_pairs import MASK_COVER, POINT_TWO, SEVENTH
    from order3_case35_h19_sixth_after_third import (
        DENSE, DEPENDENT, FAMILY, FIFTH, FOURTH_LEDGER, INDEPENDENT, LEDGERS, SEED, SIXTH,
    )
    # Each blob is one of the checked parent witnesses. The supply test only
    # reads the two columns and whether the proved floor is at least 20.
    keys = []
    for path, expected in (*LEDGERS, FOURTH_LEDGER, *FIFTH, *INDEPENDENT, *DEPENDENT,
                            *SIXTH, *SEED, *FAMILY, *DENSE, *SEVENTH, *POINT_TWO, *MASK_COVER):
        data = (ROOT / path).read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"parent witness ledger changed: {path}")
        _, rows = json.loads(gzip.decompress(data))
        keys.extend((int(a, 16), int(d, 16), 20) for a, d, *_ in rows)
    return keys


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("sha256")
    parser.add_argument("session", type=int)
    parser.add_argument("--pair", nargs=2, type=int, action="append", required=True)
    parser.add_argument("--extra-ledger", type=Path, action="append", default=[],
                        help="replay additional two-preload floor witnesses shared across point pairs")
    parser.add_argument("--write-to", type=Path)
    parser.add_argument("--fresh", action="store_true", help="enumerate the layouts again for the requested pairs and successor")
    args = parser.parse_args()
    raw = gzip.decompress(args.archive.read_bytes())
    if sha256(raw).hexdigest() != args.sha256:
        raise ValueError("starting rank archive hash mismatch")
    ranks = [(int(a, 16), int(d, 16), k) for a, d, k in json.loads(raw)]
    with ProcessPoolExecutor(max_workers=4) as pool:
        for i, j in args.pair:
            for kind in ("grouped", "weighted"):
                path = ROOT / f"case35-h19-{i}-{j}-{kind}-{args.session}.jsonl.gz"
                with gzip.open(path, "rt") as f:
                    checked = list(pool.map(verify, map(json.loads, f), chunksize=4))
                ranks.extend(checked)
                print((i, j), kind, sorted(Counter(k for _, _, k in checked).items()), flush=True)
        for ledger in args.extra_ledger:
            with gzip.open(ledger, "rt") as stream:
                checked = list(pool.map(verify, map(json.loads, stream), chunksize=4))
            ranks.extend(checked)
            print(ledger.name, sorted(Counter(k for _, _, k in checked).items()), flush=True)
    rows = remaining(ranks)
    frontiers = {(i, j): (l, d) for _, i, j, l, d in rows}
    closed = set(combinations(range(13), 2)) - set(frontiers)
    print("closed", len(closed), "of 78; columns / previous donors / covered", broader_count(closed), flush=True)
    ordered = list(dict.fromkeys(map(tuple, args.pair)))
    if rows:
        n, i, j, l, d = rows[0]
        data = frontier_bytes(l, d)
        print("successor", (i, j), len(l), len(d), n, len(maximal(l | d)), sha256(data).hexdigest(), flush=True)
        if (i, j) not in ordered:
            ordered.append((i, j))
        if args.write_to:
            path = args.write_to / f"case35-h19-{i}-{j}-sixth-frontier-{args.session}.json.gz"
            if path.exists() and gzip.decompress(path.read_bytes()) != data:
                raise ValueError("a different frontier already occupies the output path")
            path.write_bytes(gzip.compress(data, mtime=0))
    if args.fresh:
        from order3_case35_h19_masked_point_pairs import point_row
        all_ranks = raw_pool_keys() + ranks
        for i, j in ordered:
            row, recomputed = point_row(all_ranks, i, j)
            if recomputed != frontier_bytes(*frontiers.get((i, j), (set(), set()))):
                raise ValueError(f"fresh enumeration differs for {(i, j)}")
            print("fresh", row, flush=True)
    data = serialize_pools(ranks)
    print("cumulative ranks", len(ranks), sha256(data).hexdigest(), flush=True)
    if args.write_to:
        (args.write_to / f"case35-h19-verified-ranks-{args.session}.json.gz").write_bytes(gzip.compress(data, mtime=0))
