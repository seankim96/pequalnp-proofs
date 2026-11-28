"""Recover any open raw point-pair frontier from the committed 78-pair census."""
import csv
import gzip
import json
from hashlib import sha256
from pathlib import Path

from order3_case35_h19_masked_point_pairs import frontier_bytes, supply_test

ROOT = Path(__file__).parent / "results"
ARCHIVE = ROOT / "case35-h19-raw-parent-frontiers-50.json.gz"
TABLE = ROOT / "case35-h19-point-pair-census-48.csv"


def inherited_frontiers():
    words, rows = json.loads(gzip.decompress(ARCHIVE.read_bytes()))
    pool = [int(v, 16) for v in words]
    table_bytes = TABLE.read_bytes()
    if sha256(table_bytes).hexdigest() != "f4c7dca60b13dd2674ce356909992e3a280a4045c794eedcd03cf35ebccd2355":
        raise ValueError("unexpected 78-pair census")
    expected = {(int(r["left"]), int(r["right"])): r["frontier_sha256"]
                for r in csv.DictReader(table_bytes.decode().splitlines()) if r["status"] == "open"}
    for i, j, left, right in rows:
        independent, dependent = ({pool[k] for k in subset} for subset in (left, right))
        if sha256(frontier_bytes(independent, dependent)).hexdigest() != expected.pop((i, j)):
            raise ValueError(f"parent census mismatch for OR({i},{j})")
        yield i, j, independent, dependent
    if expected:
        raise ValueError("missing point-pair frontiers")


def remaining(ranks):
    result = []
    for i, j, left, right in inherited_frontiers():
        supplied = supply_test(ranks, j, i)
        left = {p for p in left if not supplied(p)}
        right = {p for p in right if not supplied(p)}
        if left or right:
            result.append((len(left | right), i, j, left, right))
    return sorted(result, key=lambda r: r[:3])


def summarize(ranks, save_to=None, suffix="sixth-frontier"):
    from itertools import combinations
    from order3_case35_h19_masked_point_pairs import broader_count
    from order3_case35_h19_zero_twelve_certificates import maximal

    rows = remaining(ranks)
    open_pairs = {(i, j) for _, i, j, _, _ in rows}
    closed_pairs = set(combinations(range(13), 2)) - open_pairs
    print("resolved raw pairs", len(closed_pairs), "of 78", flush=True)
    print("third columns, earlier-wire donors, total covered", broader_count(closed_pairs), flush=True)
    if rows:
        count, i, j, independent, dependent = rows[0]
        data = frontier_bytes(independent, dependent)
        print("next pair", i, j, "independent", len(independent), "dependent", len(dependent),
              "union", count, "maximal", len(maximal(independent | dependent)),
              "sha256", sha256(data).hexdigest(), flush=True)
        if save_to:
            path = save_to / f"case35-h19-{i}-{j}-{suffix}-50.json.gz"
            path.write_bytes(gzip.compress(data, mtime=0))


if __name__ == "__main__":
    import argparse
    from concurrent.futures import ProcessPoolExecutor
    from order3_case35_h19_third_four_twelve import ATTACHMENT, CLOSURE, NINE_TWELVE, verified
    from order3_case35_h19_zero_twelve_certificates import verify

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-next-to", type=Path, help="Existing output directory")
    parser.add_argument("--include-eight-twelve", action="store_true",
                        help="Include the OR(8,12) witness ledgers before choosing the next pair")
    args = parser.parse_args()
    ranks = verified((*ATTACHMENT, *CLOSURE, *NINE_TWELVE))
    with gzip.open(ROOT / "case35-h19-0-12-integer-50.jsonl.gz", "rt") as ledger:
        with ProcessPoolExecutor(max_workers=4) as workers:
            ranks.extend(workers.map(verify, map(json.loads, ledger), chunksize=4))
    if args.include_eight_twelve:
        from order3_case35_h19_third_eight_twelve import ATTACH, EXTEND, SUPPLEMENT, final_ranks, ledger_ranks
        ranks += ledger_ranks(ATTACH) + ledger_ranks(EXTEND) + ledger_ranks(SUPPLEMENT) + final_ranks()
    suffix = "post-eight-twelve" if args.include_eight_twelve else "sixth-frontier"
    summarize(ranks, args.write_next_to, suffix)
