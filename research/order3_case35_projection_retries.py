"""Build and audit a retry checkpoint against the immutable two-grant ledger."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import gzip
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_grant1584_exchange import limit_memory
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_two_grant_packing import (
    check_projection, confirmed, exchange_rounds, projected_jobs,
)


def summarize(parent, attempts, followups=()):
    bulk = parent["two_grant_packing"]
    previous = {tuple(pair) for item in bulk["projections"] if confirmed(item)
                for pair in item["members"]}
    by_group = {tuple(map(tuple, item["members"])): item for item in attempts}
    expected = [tuple(map(tuple, group)) for group in bulk["unfinished"]]
    assert len(by_group) == len(attempts) and set(by_group) == set(expected)
    ordered = [by_group[key] for key in expected]
    for key, item in zip(expected, ordered, strict=True):
        assert item["result"]["rank"] == key[0][1]
    for item in followups:
        key = tuple(map(tuple, item["members"]))
        assert key in by_group and not confirmed(by_group[key])
        assert item["result"]["rank"] == key[0][1]
        by_group[key] = item
    cleared = previous | {tuple(pair) for item in by_group.values() if confirmed(item)
                          for pair in item["members"]}
    rounds, remaining = exchange_rounds(bulk["records"], [parent["packing"]["first"]], cleared)
    return dict(unit=parent["unit"], case=parent["case"], remaining_indices=remaining,
                unfinished=projected_jobs(bulk["records"], remaining, cleared),
                final_rounds=rounds, projections=ordered)


def verify_lineage(parent, archive):
    """Check stored frontier provenance and regenerate the original first-grant family."""
    from order3_case35_first_or_envelopes import run
    assert run() == archive
    current = parent
    while "prior_checkpoint" in current:
        blob = Path(current["prior_checkpoint"]).read_bytes()
        assert sha256(blob).hexdigest() == current["prior_sha256"]
        older = json.loads(gzip.decompress(blob))
        assert set(current["remaining_indices"]) <= set(older["remaining_indices"])
        assert older["parent_inflated_sha256"] == parent["parent_inflated_sha256"]
        current = older
    remaining = set(current["remaining_indices"])
    removed = {i for group in current["groups"] for i in group["representative_indices"]}
    assert not remaining & removed and remaining | removed == set(range(len(archive)))


def reproduce(bank, first, item):
    checked = check_projection(bank, first, item["members"], item["seconds"], item["raw_seconds"])
    if not confirmed(checked):
        raise RuntimeError(f"Unconfirmed replay for {item['members']}: {checked}")
    assert checked == item


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    record = json.loads(gzip.decompress(args.checkpoint.read_bytes()))
    source = Path(record["prior_checkpoint"]).read_bytes()
    assert sha256(source).hexdigest() == record["prior_sha256"]
    parent = json.loads(gzip.decompress(source))
    followups = record.get("followups", [])
    result = summarize(parent, record["projections"], followups)
    assert all(record[k] == v for k, v in result.items())
    if args.replay:
        raw = gzip.decompress(Path(parent["parent_archive"]).read_bytes())
        assert sha256(raw).hexdigest() == parent["parent_inflated_sha256"]
        first = [int(v, 16) for v in json.loads(raw)]
        verify_lineage(parent, first)
        worker = partial(reproduce, tuple(parent_pool()), first)
        with ProcessPoolExecutor(4, initializer=limit_memory) as pool:
            list(pool.map(worker, filter(confirmed, record["projections"] + followups)))
    print(f"{sum(map(confirmed, record['projections'] + followups))} confirmed; "
          f"{len(record['remaining_indices'])} first ranks and {len(record['unfinished'])} jobs remain")


if __name__ == "__main__":
    main()
