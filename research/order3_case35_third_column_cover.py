"""Compute the irredundant signed cover and extract a masked third-OR frontier."""
import argparse
import gzip
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import verify
from order3_case35_h19_sixth_after_third import serialize_pools
from order3_case35_h19_extend_census import raw_pool_keys
from order3_case35_h19_raw_frontier_index import remaining
from order3_case35_h19_masked_point_pairs import (
    census, dominates, frontier_bytes, guard_unions, prefix_sources, prove_common,
)
from order3_case35_h19_zero_twelve_certificates import maximal


def witnesses(old):
    guard = old[32]
    choices = {}
    for i, j in combinations_with_replacement(range(len(old)), 2):
        for mask in range(4):
            left = old[i] & guard if mask & 1 else old[i]
            right = old[j] & guard if mask & 2 else old[j]
            choices.setdefault(left | right, (i, j, mask))
    assert set(choices) == set(guard_unions(old))
    return choices


def cover(columns, donors):
    residual = sorted(y for y in columns if not any(dominates(d, y) for d in donors))
    representatives = [y for y in residual if not any(
        x != y and dominates(x, y) for x in residual)]
    # Independent order check: flip negative bits and use ordinary subset order.
    neg = ((1 << 468) - 1) << 52
    def contains(x, y):
        return ((y ^ neg) & ~(x ^ neg)) == 0
    owners = {y: [x for x in representatives if contains(x, y)] for y in residual}
    assert all(owners.values()) and all(owners[x] == [x] for x in representatives)
    return residual, Counter(x for xs in owners.values() for x in xs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("digest")
    parser.add_argument("output", type=Path, help="directory for the selected frontier")
    parser.add_argument("--masked-ledger", type=Path, action="append", default=[],
                        help="replay new two-preload witnesses before testing masked OR(19,36)")
    args = parser.parse_args()
    raw = gzip.decompress(args.archive.read_bytes())
    if sha256(raw).hexdigest() != args.digest:
        raise ValueError("rank archive mismatch")
    ranks = [(int(c, 16), int(d, 16), k) for c, d, k in json.loads(raw)]
    open_pairs = {(i, j) for _, i, j, _, _ in remaining(ranks)}
    old = prefix_sources()
    cols = witnesses(old)
    known = [v for k, v in enumerate(old) if k != 32]
    known += [old[i] | old[j] for i, j in combinations(range(13), 2)
              if (i, j) not in open_pairs]
    if args.masked_ledger:
        for ledger in args.masked_ledger:
            with gzip.open(ledger, "rt") as evidence:
                ranks.extend(verify(json.loads(line)) for line in evidence)
        archive = serialize_pools(ranks)
        (args.output / "case35-h19-postmask-ranks-72.json.gz").write_bytes(
            gzip.compress(archive, mtime=0))
        print("postmask ranks / digest", len(ranks), sha256(archive).hexdigest(), flush=True)
    checked = raw_pool_keys() + ranks
    print("common independent pairs", prove_common(checked), flush=True)
    if args.masked_ledger:
        _, _, _, left, dep = census(checked, 19, 36, 1)
        print("re-enumerated masked (19,36,1) independent / dependent", len(left), len(dep), flush=True)
        if not left and not dep:
            known.append((old[19] & old[32]) | old[36])
    residual, counts = cover(cols, known)
    print("all / uncovered / maximal", len(cols), len(residual), len(counts), flush=True)
    # Select a largest down-set whose operands the existing census accepts.
    supported = [v for v in counts if cols[v][1] < len(old) - 2]
    winner = min(supported, key=lambda v: (-counts[v], cols[v]))
    i, j, mask = cols[winner]
    print("next operands / guard mask / dominated residual columns",
          i, j, mask, counts[winner], flush=True)
    total, pairs, triples, left, dep = census(checked, i, j, mask)
    encoded = frontier_bytes(left, dep)
    print("fourth OR columns / dependent pairs / surviving triples / independent / dependent / maximal / sha256",
          total, pairs, triples, len(left), len(dep), len(maximal(left | dep)),
          sha256(encoded).hexdigest(), flush=True)
    stage = "postmask" if args.masked_ledger else "sixth"
    name = f"case35-h19-{i}-{j}-mask{mask}-{stage}-frontier-72.json.gz"
    (args.output / name).write_bytes(gzip.compress(encoded, mtime=0))
