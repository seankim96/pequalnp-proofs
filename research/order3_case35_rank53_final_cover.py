"""Continue the two surviving fourth ORs, preserving every uncovered branch."""
from hashlib import sha256
import json
import gzip
from pathlib import Path
import signal
import argparse

from order3_case35_first_or_batch import timeout_handler
from order3_case35_rank53_third_cover import census

PARENT = Path("research/results/case35-rank53-fourth-batch-197.json.gz")


def run():
    parent=json.loads(gzip.decompress(PARENT.read_bytes()))
    assert all(j["verdict"] in ("OPEN","EXCLUDED") for j in parent["jobs"])
    frontier=[(j["third"],r) for j in parent["jobs"] for r in j["remaining"]]
    jobs=[]
    signal.signal(signal.SIGALRM, timeout_handler)
    for _ in range(4):
        if not frontier or len(frontier)>8:
            break
        following=[]
        timed_out=False
        for path in frontier:
            signal.alarm(90)
            try:
                rec=census(path[0],path[1:])
            except TimeoutError:
                jobs.append(dict(path=path,verdict="UNKNOWN"))
                following.append(path)
                timed_out=True
                continue
            finally:
                signal.alarm(0)
            rest=rec["remaining_indices"]
            jobs.append(dict(path=path, total=rec["choice_count"], excluded=len(rec["excluded"]),
                             survivors=rest, choices_sha256=rec["ordered_choices_sha256"],
                             evidence_sha256=sha256(json.dumps(rec["excluded"],separators=(",", ":")).encode()).hexdigest()))
            following.extend((*path,k) for k in rest)
        frontier=following
        if timed_out:
            break
    return dict(parent_sha256=sha256(PARENT.read_bytes()).hexdigest(),per_path_seconds=90,jobs=jobs,
                frontier=frontier)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",type=Path)
    ap.add_argument("--verify",type=Path)
    args=ap.parse_args()
    rec=run()
    if args.write:
        args.write.write_bytes(gzip.compress(json.dumps(rec,separators=(",", ":")).encode(),mtime=0))
    if args.verify:
        assert json.loads(json.dumps(rec))==json.loads(gzip.decompress(args.verify.read_bytes()))
    print([(j["path"],j.get("total"),len(j.get("survivors",[]))) for j in rec["jobs"]],rec["frontier"])
