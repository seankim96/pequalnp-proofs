"""Continue OR(8,12) after the fourth-point-attachment witnesses."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
import random

from order3_case35_h19_and_or_and import check_record
from order3_case35_h19_eight_twelve_attachments import ROOT, attachment_hits, branch_frontier
from order3_case35_h19_masked_point_pairs import dominates, supply_test
from order3_case35_h19_zero_twelve_certificates import discover, maximal, verify

ATTACH = ROOT / "case35-h19-8-12-attachment-witnesses-50.jsonl.gz"
EXTEND = ROOT / "case35-h19-8-12-additional-witnesses-50.jsonl.gz"


SUPPLEMENT = ROOT / "case35-h19-8-12-reordered-witnesses-50.jsonl.gz"


FINAL = ROOT / "case35-h19-8-12-final-witnesses-50.json.gz"


def final_ranks():
    with gzip.open(FINAL, "rt") as stream:
        entries = json.load(stream)
    ranks = []
    for a, d, certificate, extra, floor in entries:
        rank = check_record((int(a, 16), int(d, 16), certificate, extra))
        if rank[2] != floor:
            raise ValueError("final certificate has a different replayed floor")
        ranks.append(rank)
    return ranks


def prioritized_witness(product):
    for seed in range(24):
        order = list(range(468))
        random.Random(seed).shuffle(order)
        row = discover(product, order)
        if row is not None:
            return seed, row
    return None


def ledger_ranks(path):
    with gzip.open(path, "rt") as stream, ProcessPoolExecutor(max_workers=4) as pool:
        return list(pool.map(verify, map(json.loads, stream), chunksize=4))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("discover", "supplement", "verify"))
    args = parser.parse_args()
    frontier = branch_frontier()
    if args.mode == "discover":
        # Discovery may overlap attachment discovery. Replay below checks all donors.
        attached = set.union(*(attachment_hits(frontier, p)[2] for p in range(13) if p not in (8, 12)))
        witnesses = maximal(attached)
        targets = [p for p in maximal(frontier) if not any(dominates(w, p) for w in witnesses)]
        print("uncovered maximal discovery targets", len(targets), flush=True)
        with ProcessPoolExecutor(max_workers=4) as pool, gzip.open(EXTEND, "wt") as out:
            for row in pool.map(discover, targets):
                if row is not None:
                    print(json.dumps(row, separators=(",", ":")), file=out)
    elif args.mode == "supplement":
        # Discovery only uses recorded floors to select work. Verify replays every witness.
        proposed = []
        for path in (ATTACH, EXTEND):
            with gzip.open(path, "rt") as stream:
                proposed.extend((int(a, 16), int(b, 16), k)
                                for a, b, _, k in map(json.loads, stream))
        covers = supply_test(proposed, 12, 8)
        targets = maximal({p for p in frontier if not covers(p)})
        print("maximal targets before reordered search", len(targets), flush=True)
        with ProcessPoolExecutor(max_workers=4) as pool, gzip.open(SUPPLEMENT, "wt") as out:
            for result in pool.map(prioritized_witness, targets):
                if result is not None:
                    seed, row = result
                    print("reordered seed", seed, "checked floor", row[3], flush=True)
                    print(json.dumps(row, separators=(",", ":")), file=out)
    else:
        earlier = ledger_ranks(ATTACH)
        extra = ledger_ranks(EXTEND)
        supplements = ledger_ranks(SUPPLEMENT)
        final = final_ranks()
        covers = supply_test(earlier + extra + supplements + final, 12, 8)
        print("last four candidates: certified floors", [k for _, _, k in final])
        print("reordered floors", sorted(Counter(k for _, _, k in supplements).items()))
        left = {p for p in frontier if not covers(p)}
        print("attachment and additional certificates", len(earlier), len(extra))
        print("additional floors", sorted(Counter(k for _, _, k in extra).items()))
        print("surviving OR(8,12) products", len(left), "of", len(frontier),
              "maximal", len(maximal(left)))
        if left:
            print("unresolved maximal columns", [hex(p) for p in maximal(left)])
