"""Replay each recorded OR evasion query in the Case 35 fixed second-rank ledger."""
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import argparse
import json
from pathlib import Path
from order3_case35_first10_certify import audit_root, certify

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", nargs="?", type=Path, default=Path(__file__).with_name("results") / "case35-first14-r171-fourths-226.json")
    path = parser.parse_args().ledger
    stage = json.loads(path.read_bytes())
    assert stage["first_rank"] == 14
    ranks = {j["path"][0] for j in stage["jobs"]}
    assert len(ranks) == 1
    audit_root(ranks.pop(), 14)
    with ProcessPoolExecutor(max_workers=3) as pool:
        for record in pool.map(partial(certify, first_rank=14), stage["jobs"]):
            print(json.dumps(record, separators=(",", ":")), flush=True)
