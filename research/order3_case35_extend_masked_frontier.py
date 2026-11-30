"""Replay masked third-OR cuts, then save the next maximal third column's sixth-AND frontier."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import verify
from order3_case35_h19_extend_census import raw_pool_keys
from order3_case35_h19_masked_point_pairs import (
    census, dominates, frontier_bytes, parent_pool, prefix_sources, prove_common,
)
from order3_case35_h19_raw_frontier_index import remaining
from order3_case35_h19_sixth_after_third import serialize_pools, third_column
from order3_case35_h19_zero_twelve_certificates import maximal
from order3_case35_third_column_cover import cover, witnesses


def save(output, name, data):
    path = output / name
    if path.exists() and gzip.decompress(path.read_bytes()) != data:
        raise ValueError(f"different content at {path}")
    path.write_bytes(gzip.compress(data, mtime=0))
    return sha256(data).hexdigest()


def main(args):
    raw = gzip.decompress(args.archive.read_bytes())
    if sha256(raw).hexdigest() != args.digest:
        raise ValueError("unexpected starting rank archive")
    ranks = [(int(a, 16), int(d, 16), k) for a, d, k in json.loads(raw)]
    with ProcessPoolExecutor(max_workers=4) as workers:
        for ledger in args.ledger:
            with gzip.open(ledger, "rt") as stream:
                new = list(workers.map(verify, map(json.loads, stream), chunksize=4))
            print(ledger.name, sorted(Counter(k for _, _, k in new).items()), flush=True)
            ranks.extend(new)
    if remaining(ranks):
        raise ValueError("raw point-pair base is incomplete")
    checked = raw_pool_keys() + ranks
    print("common independent pairs", prove_common(checked), flush=True)
    base = parent_pool()
    old = prefix_sources()
    guard = old[32]
    cols = witnesses(old)
    # Check every physical encoding, including masks and the two latest prefix wires.
    by_mask = [Counter() for _ in range(4)]
    for i, j in combinations_with_replacement(range(len(old)), 2):
        for m in range(4):
            a = old[i] & guard if m & 1 else old[i]
            b = old[j] & guard if m & 2 else old[j]
            if third_column(base, i, j, m) != a | b:
                raise ValueError((i, j, m))
            by_mask[m][a | b] += 1
    print("source layouts / unique columns", sum(v.total() for v in by_mask), len(cols), flush=True)
    known = [w for i, w in enumerate(old) if i != 32]
    known.extend(old[i] | old[j] for i, j in combinations(range(13), 2))
    for i, j, m in args.case:
        n, pairs, triples, left, dep = census(checked, i, j, m)
        print("fresh", (i, j, m), n, pairs, triples, len(left), len(dep), flush=True)
        if left or dep:
            raise ValueError(f"unresolved third column {(i, j, m)}")
        known.append(third_column(base, i, j, m))
    archive_hash = save(args.output, f"case35-h19-postmask-ranks-{args.session}.json.gz",
                        serialize_pools(ranks))
    print("ranks / sha256", len(ranks), archive_hash, flush=True)
    while True:
        residual, counts = cover(cols, known)
        print("covered / residual / maximal", len(cols) - len(residual), len(residual), len(counts), flush=True)
        unseen = set(residual)
        for m, histogram in enumerate(by_mask):
            missing = unseen.intersection(histogram)
            print("mask / distinct / distinct missing / layouts missing", m, len(histogram),
                  len(missing), sum(histogram[y] for y in missing), flush=True)
            if m == 3:
                print("double-masked maximal representatives", len(maximal(missing)), flush=True)
        if not counts:
            return
        winner = min(counts, key=lambda w: (-counts[w], cols[w]))
        i, j, m = cols[winner]
        n, pairs, triples, left, dep = census(checked, i, j, m)
        digest = save(args.output, f"case35-h19-{i}-{j}-mask{m}-postmask-frontier-{args.session}.json.gz",
                      frontier_bytes(left, dep))
        print("next / down-set", (i, j, m), counts[winner], flush=True)
        print("OR columns / dependent pairs / triples / independent / dependent / union / maximal / sha256",
              n, pairs, triples, len(left), len(dep), len(left | dep), len(maximal(left | dep)), digest, flush=True)
        if left or dep or not args.skip_empty:
            break
        known.append(winner)
        print("closed empty third column", (i, j, m), flush=True)

    # A pair of preloads is a single choice. Count survivors that would disappear
    # if the two required columns were allowed to draw from unrelated certificates.
    first = old[43]
    marginal = set()
    joint = set()
    for a, d, floor in checked:
        if floor >= 20:
            pool = {a, d, a & guard, d & guard}
            marginal.update(pool)
            if any(dominates(w, first) for w in pool):
                joint.update(pool)
    for p in left | dep:
        if any(dominates(w, p) for w in joint):
            raise ValueError("joint donor was missed by the census")
    nonjoint = sum(any(dominates(w, p) for w in marginal) for p in left | dep)
    print("survivors with marginal but no common-pool coverage", nonjoint, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("digest")
    parser.add_argument("session", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--case", nargs=3, type=int, action="append", required=True)
    parser.add_argument("--ledger", type=Path, action="append", default=[])
    parser.add_argument("--skip-empty", action="store_true",
                        help="incorporate empty third columns until a nonempty frontier is found")
    main(parser.parse_args())
