"""Screen a prepaid first-OR grant using ranked negative rows; report every supplied target."""
import argparse
import gzip
import json
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms, dominates
from order3_case35_grant_search import screen
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver


def run(grant, rows, depth, archive):
    bank = [*parent_pool(), grant]
    rows = sorted(set(rows))
    mask = FLAGS | sum(1 << (52 + r) for r in rows)
    _, terms = canonical_terms([w & mask for w in bank])
    targets = json.loads(gzip.decompress(archive.read_bytes()))
    supplied = [i for i, t in enumerate(targets)
                if any(dominates(w, int(t, 16) & mask) for w in terms)]
    print(json.dumps(dict(rows=rows, supplied=supplied)), flush=True)
    frontier = screen(bank, rows, 18, depth)
    print("OPEN" if frontier else "EXCLUDED", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("grant_file", type=Path)
    ap.add_argument("rows", type=int, nargs="?", choices=range(1, 469), metavar="1..468")
    ap.add_argument("--depth", type=int, default=7, choices=range(1, 19))
    ap.add_argument("--targets", type=Path,
                    default=Path("research/results/case35-first-or-envelopes-160.json.gz"))
    ap.add_argument("--keep-rows", nargs="+", type=int, choices=range(468), metavar="0..467")
    args = ap.parse_args()
    grant = int(json.loads(gzip.decompress(args.grant_file.read_bytes()))[0], 16)
    if (args.rows is None) == (args.keep_rows is None):
        ap.error("supply a ranked row count or an explicit --keep-rows list")
    rows = args.keep_rows
    if rows is None:
        bank = [*parent_pool(), grant]
        rows = sorted(range(468), key=lambda r: (-cover_solver(bank, r)(FLAGS), r))[:args.rows]
    run(grant, rows, args.depth, args.targets)
