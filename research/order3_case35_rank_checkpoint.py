"""Rebuild or load the verified ranks added since the run-48 raw-pair census."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_h19_raw_frontier_index import ROOT
from order3_case35_h19_third_four_twelve import ATTACHMENT, CLOSURE, NINE_TWELVE, verified
from order3_case35_h19_third_eight_twelve import ATTACH, EXTEND, SUPPLEMENT, final_ranks, ledger_ranks
from order3_case35_h19_sixth_after_third import serialize_pools
from order3_case35_h19_zero_twelve_certificates import verify

PARENT_DIGEST = "a33ece0e6d10b0c8ed346bd9b2ebea2598370916f6a96932ae5541af5aee2e14"
ARCHIVE = ROOT / "case35-h19-verified-parent-ranks-51.json.gz"


def replay():
    ranks = verified((*ATTACHMENT, *CLOSURE, *NINE_TWELVE))
    with gzip.open(ROOT / "case35-h19-0-12-integer-50.jsonl.gz", "rt") as stream:
        with ProcessPoolExecutor(max_workers=4) as pool:
            ranks.extend(pool.map(verify, map(json.loads, stream), chunksize=4))
    for ledger in (ATTACH, EXTEND, SUPPLEMENT):
        ranks += ledger_ranks(ledger)
    ranks += final_ranks()
    return serialize_pools(ranks)


def load():
    data = gzip.decompress(ARCHIVE.read_bytes())
    if sha256(data).hexdigest() != PARENT_DIGEST:
        raise ValueError("rank archive differs from the verified parent")
    return [(int(a, 16), int(d, 16), k) for a, d, k in json.loads(data)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = replay()
    if sha256(data).hexdigest() != PARENT_DIGEST:
        raise ValueError("replayed ranks differ from the run-50 checkpoint")
    print("checked ranks", len(json.loads(data)), "sha256", sha256(data).hexdigest())
    if args.output:
        args.output.write_bytes(gzip.compress(data, mtime=0))
