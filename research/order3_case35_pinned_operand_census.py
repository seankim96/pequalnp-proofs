"""Case 35, OR(9,11): certify free receiver widths with one pinned AND operand."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
import gzip
import io
import json

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

from order3_case35_h19_masked_point_pairs import dominates, guard_unions, prefix_sources
from order3_case35_residual_receiver_colors import ALL, BASE, ROOT, SIZE, members, starting_graph

PREFIX = [*prefix_sources(), BASE[9] | BASE[11]]
OPERANDS = guard_unions(PREFIX)
GRAPH = starting_graph(True)
EXCEPTIONS = ROOT / "case35-h19-9-11-pinned-cliques-53.json"


def bounds(mask):
    """Generate and verify an explicit clique and partition on one fiber."""
    live, clique = mask, 0
    while live:
        v = max(members(live), key=lambda u: (GRAPH[u] & live).bit_count())
        clique |= 1 << v
        live &= GRAPH[v]
    classes = []
    for v in sorted(members(mask), key=lambda u: -(GRAPH[u] & mask).bit_count()):
        for j, group in enumerate(classes):
            if not group & GRAPH[v]:
                classes[j] |= 1 << v
                break
        else:
            classes.append(1 << v)
    return clique, classes


def check_fiber(mask, clique, classes):
    if clique & ~mask or any((clique & ~(1 << v)) & ~GRAPH[v] for v in members(clique)):
        raise ValueError("invalid fiber clique")
    seen = 0
    for group in classes:
        if not group or seen & group or any(GRAPH[v] & group for v in members(group)):
            raise ValueError("invalid independent color class")
        seen |= group
    if seen != mask:
        raise ValueError("color classes do not partition the fiber")


def split_job(item):
    mask, strengthened = item
    sizes = []
    for side in (mask, ALL ^ mask):
        clique, groups = bounds(side)
        if strengthened is not None:
            candidates = [c for c in strengthened if not c & ~side]
            if candidates:
                clique = max([clique, *candidates], key=int.bit_count)
        check_fiber(side, clique, groups)
        sizes.append((clique.bit_count(), len(groups)))
    lo, hi = map(max, zip(*sizes))
    if (lo-1).bit_length() != (hi-1).bit_length():
        raise ValueError(f"undetermined receiver width for {mask:x}")
    return mask, (lo, hi)


def csv_bytes(rows):
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerows(rows)
    return out.getvalue().encode()


def fiber_census():
    better = {}
    for key, xs in json.loads(EXCEPTIONS.read_text()).items():
        i, j = map(int, key.split(","))
        m = (PREFIX[i] | PREFIX[j]) >> 52
        better[min(m, ALL ^ m)] = [int(x, 16) for x in xs]
    keys = [min(c >> 52, ALL ^ (c >> 52)) for c in OPERANDS]
    with ProcessPoolExecutor(max_workers=4) as workers:
        results = dict(workers.map(split_job, [(m, better.get(m)) for m in sorted(set(keys))], chunksize=5))
    counts = Counter()
    rows = [("operand_index", "negative_ones", "clique_lower", "coloring_upper", "least_free_bits")]
    for index, (x, key) in enumerate(zip(OPERANDS, keys)):
        lo, hi = results[key]
        bits = (hi-1).bit_length()
        counts[bits] += 1
        rows.append((index, (x >> 52).bit_count(), lo, hi, bits))
    print("operand columns", len(keys), "unordered splits", len(results), "minimum bits", sorted(counts.items()))
    return csv_bytes(rows)


def validate_hall(matrix, matching):
    """Close alternating reachability and verify the strict Hall deficiency."""
    left = matching < 0
    while True:
        right = np.any(matrix[left], axis=0)
        matched = matching >= 0
        new = left | (matched & right[matching.clip(min=0)])
        if np.array_equal(left, new):
            break
        left = new
    if int(right.sum()) >= int(left.sum()):
        raise ValueError("no strict Hall obstruction")


def palette_census(i, j):
    pin = PREFIX[i] | PREFIX[j]
    m = pin >> 52
    left, right = [bounds(s)[1] for s in (ALL^m, m)]
    q = max(len(left), len(right))
    left.extend([0] * (q - len(left)))
    right.extend([0] * (q - len(right)))
    n = len(OPERANDS)
    universe = (1 << n) - 1
    values = [sum(((col >> (v+52)) & 1) << a for a, col in enumerate(OPERANDS)) for v in range(SIZE)]
    packed = []
    for a in left:
        for b in right:
            ok = universe
            for u in members(a):
                for v in members(b & GRAPH[u]):
                    ok &= values[u] ^ values[v]
            packed.append(ok.to_bytes((n+7)//8, "little"))
    tensor = np.unpackbits(np.frombuffer(b"".join(packed), dtype=np.uint8).reshape(q*q, -1),
                           axis=1, bitorder="little")[:, :n]
    rows = [("mate_index", "perfect_matching", "product_escapes_operand_dominance")]
    yes = useful = 0
    for idx, mate in enumerate(OPERANDS):
        matrix = tensor[:, idx].reshape(q, q)
        matching = maximum_bipartite_matching(csr_matrix(matrix), perm_type="column")
        escapes = not any(dominates(v, pin & mate) for v in (pin, mate, pin & BASE[32], mate & BASE[32]))
        matched = bool(np.all(matching >= 0))
        if matched:
            if len(set(matching)) != q:
                raise ValueError("non-injective palette permutation")
            part = mate >> 52
            for a, col in zip(left, matching):
                b = right[col]
                for u in members(a):
                    same_side = part if (part >> u) & 1 else ALL ^ part
                    if GRAPH[u] & b & same_side:
                        raise ValueError("unseparated cross edge")
            yes += 1
            useful += int(escapes)
        else:
            validate_hall(matrix, matching)
        rows.append((idx, int(matched), int(escapes)))
    print(f"pin OR({i},{j}), palette {q}:", yes, "admit a matching;", useful, "also escape dominance")
    return csv_bytes(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("write", "verify"))
    args = parser.parse_args()
    ledgers = [("pinned-widths", fiber_census()), ("palette-10-11", palette_census(10, 11)),
               ("palette-15-41", palette_census(15, 41))]
    for name, data in ledgers:
        f = ROOT / f"case35-h19-9-11-{name}-53.csv.gz"
        if args.action == "write":
            f.write_bytes(gzip.compress(data, mtime=0))
        elif gzip.decompress(f.read_bytes()) != data:
            raise ValueError(f"stored census differs in {f.name}")
