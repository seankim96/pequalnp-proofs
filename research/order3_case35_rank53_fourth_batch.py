"""Summarize a full fourth-OR cover census for each surviving third grant."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import gzip
import json
from pathlib import Path
import signal

from order3_case35_first_or_batch import timeout_handler
from order3_case35_rank53_third_cover import census

THIRDS = Path("research/results/case35-rank53-third-cover-197.json.gz")


def job(rank):
    signal.signal(signal.SIGALRM, timeout_handler)
    signal.alarm(120)
    try:
        record = census(rank)
    except TimeoutError:
        return dict(third=rank, verdict="UNKNOWN", reason="timeout")
    finally:
        signal.alarm(0)
    remaining = record["remaining_indices"]
    return dict(third=rank, total=record["choice_count"], excluded=len(record["excluded"]),
                remaining=remaining, verdict="OPEN" if remaining else "EXCLUDED",
                choice_digest=record["ordered_choices_sha256"],
                witness_digest=sha256(json.dumps(record["excluded"],separators=(",", ":")).encode()).hexdigest())


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",type=Path)
    ap.add_argument("--verify",type=Path)
    args=ap.parse_args()
    parent=json.loads(gzip.decompress(THIRDS.read_bytes()))
    with ProcessPoolExecutor(max_workers=3) as pool:
        jobs=list(pool.map(job,parent["remaining_indices"]))
    record=dict(parent_sha256=sha256(THIRDS.read_bytes()).hexdigest(),seconds_per_rank=120,workers=3,jobs=jobs)
    if args.write:
        args.write.write_bytes(gzip.compress(json.dumps(record,separators=(",", ":")).encode(),mtime=0))
    if args.verify:
        assert record == json.loads(gzip.decompress(args.verify.read_bytes()))
    print([(j["third"],j["verdict"],len(j.get("remaining",[]))) for j in jobs])
