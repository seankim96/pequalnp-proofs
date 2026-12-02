"""Replay masked third-OR cuts, then save the next maximal third column's sixth-AND frontier."""
import argparse
from ast import literal_eval
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

from order3_case35_first_or import packing
from order3_case35_grouped_prefix_frontier import verify
from order3_case35_h19_fifth_gate import guard_unions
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


def check_pivot_layouts(checked, base, old, certificate):
    i, j, m = certificate["column"]
    pivot, flags = certificate["packing"]
    column = third_column(base, i, j, m)
    _, _, _, independent, dependent = census(checked, i, j, m)
    if dependent:
        raise ValueError("independent-layout proof cannot discharge a dependent product")
    # The next two ORs use old wires or guarded old wires in either order.
    prefix = [*old, column]
    choices = guard_unions(prefix)
    guard = base[32]
    free = set(prefix) | {w & guard for w in prefix}
    layouts = 0
    for product in independent:
        operands = [w for w in choices if w & product == product]
        count = 0
        for a, b in combinations_with_replacement(operands, 2):
            if a & b != product:
                continue
            if a == b or a in free or b in free:
                raise ValueError("both independent OR outputs must be accounted for")
            pool = [*prefix, a, b, product]
            packing(pool + [w & guard for w in pool], (pivot, flags))
            count += 1
        if not count:
            raise ValueError("product has no matching independent layout")
        layouts += count
    # Two fixed ORs and two variable ORs consume four of the nineteen.
    # A support of size h at the false pivot needs at least h - 1 further ORs.
    if len(flags) - 1 <= 19 - 4:
        raise ValueError("pivot lower bound fits the remaining OR budget")
    print("pivot column / products / layouts / row / further OR floor",
          (i, j, m), len(independent), layouts, pivot, len(flags) - 1, flush=True)
    return column


def third_or_packings(source, old, columns):
    """Replay the literal bank and row selections used in PlaneCase35ThirdOrPacking."""
    text = source.read_text()
    bank = literal_eval(text.split("private def words : List Nat := ", 1)[1]
                        .split("private def pool", 1)[0].strip())
    layouts = literal_eval(text.split("private def packings : List (Nat × List Nat) := ", 1)[1]
                           .split("private def pivot", 1)[0].strip())
    guard = old[32]
    if bank != old + [w & guard for w in old] or len(layouts) != 6:
        raise ValueError("prefix bank or packing family differs from the theorem")
    covered = set()
    gains = []
    for row, flags in layouts:
        if len(flags) != 19:
            raise ValueError("packing must force eighteen subsequent ORs")
        j, mask = packing(bank, (row - 52, flags))
        new = {z for z in columns if (z >> (52 + j)) & 1 or (z & mask).bit_count() <= 1}
        gains.append(len(new - covered))
        covered.update(new)
    print("third ORs directly excluded / remaining / gains", len(covered),
          len(columns) - len(covered), gains, flush=True)
    return covered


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
    if args.prefix_packings:
        excluded = third_or_packings(args.prefix_packings, old, cols)
        print("excluded physical layouts per mask",
              [sum(hist[y] for y in excluded) for hist in by_mask], flush=True)
        known.extend(sorted(excluded))
    for i, j, m in args.case:
        n, pairs, triples, left, dep = census(checked, i, j, m)
        print("fresh", (i, j, m), n, pairs, triples, len(left), len(dep), flush=True)
        if left or dep:
            raise ValueError(f"unresolved third column {(i, j, m)}")
        known.append(third_column(base, i, j, m))
    for path in args.pivot:
        known.append(check_pivot_layouts(checked, base, old, json.loads(path.read_bytes())))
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
    parser.add_argument("--pivot", type=Path, action="append", default=[],
                        help="close residual independent OR layouts by a signed pivot packing")
    parser.add_argument("--prefix-packings", type=Path,
                        help="replay the checked third-OR packing family from its Lean source")
    parser.add_argument("--skip-empty", action="store_true",
                        help="incorporate empty third columns until a nonempty frontier is found")
    main(parser.parse_args())
