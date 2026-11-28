"""Exact palette-extension costs for fixed fiber partitions after a specified third OR.

For every physical fifth OR, save both a partial matching of compatible color
classes and a Hall subset proving that the same number of extra colors is required.
"""
import argparse
from collections import Counter
import gzip
import json

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

from order3_case35_h19_masked_point_pairs import guard_unions, prefix_sources
from order3_case35_pinned_operand_census import ALL, BASE, GRAPH, ROOT, SIZE, bounds, check_fiber, members


def classes_for(mask):
    clique, groups = bounds(mask)
    check_fiber(mask, clique, groups)
    return groups


def compatibility(left, right, mates):
    universe = (1 << len(mates)) - 1
    columns = [sum(((mate >> (52 + v)) & 1) << i for i, mate in enumerate(mates))
               for v in range(SIZE)]
    width = (len(mates) + 7) // 8
    blocks = []
    for group in left:
        for other in right:
            allowed = universe
            for u in members(group):
                for v in members(other & GRAPH[u]):
                    allowed &= columns[u] ^ columns[v]
            blocks.append(allowed.to_bytes(width, "little"))
    data = np.frombuffer(b"".join(blocks), np.uint8).reshape(len(left), len(right), width)
    return np.unpackbits(data, axis=2, bitorder="little")[:, :, :len(mates)]


def witnesses(matrix):
    matching = maximum_bipartite_matching(csr_matrix(matrix), perm_type="column")
    selected = matching < 0
    while True:
        neighbors = matrix[selected].any(axis=0)
        larger = selected | ((matching >= 0) & neighbors[matching.clip(min=0)])
        if np.array_equal(larger, selected):
            return matching.tolist(), sum(1 << int(i) for i in np.flatnonzero(selected))
        selected = larger


def check(matrix, matching, subset):
    q = len(matrix)
    if len(matching) != q or any(k < -1 or k >= q for k in matching):
        raise ValueError("invalid partial matching")
    used = [k for k in matching if k >= 0]
    if len(used) != len(set(used)) or any(not matrix[i,k] for i,k in enumerate(matching) if k >= 0):
        raise ValueError("upper witness collides")
    if subset < 0 or subset.bit_length() > q:
        raise ValueError("Hall subset out of range")
    neighbors = matrix[list(members(subset))].any(axis=0)
    deficit = q - len(used)
    if subset.bit_count() - int(neighbors.sum()) != deficit:
        raise ValueError("Hall lower bound and constructed upper bound disagree")
    return deficit


def census(pair, mode, third=(7, 9), session=54):
    prefix = [*prefix_sources(), BASE[third[0]] | BASE[third[1]]]
    a, b = pair
    pin = prefix[a] | prefix[b]
    mates = guard_unions([*prefix, pin])
    independent = set(guard_unions(prefix))
    mask = pin >> 52
    left, right = classes_for(ALL ^ mask), classes_for(mask)
    q = max(len(left),len(right))
    left.extend([0] * (q-len(left)))
    right.extend([0] * (q-len(right)))
    tensor = compatibility(left,right,mates)
    output = ROOT / f"case35-h19-{third[0]}-{third[1]}-pin-{a}-{b}-palette-deficiency-{session}.json.gz"
    header = {"left": list(map(hex,left)), "right": list(map(hex,right))}
    if mode == "verify":
        saved, rows = json.loads(gzip.decompress(output.read_bytes()))
        if header != saved or len(rows) != len(mates):
            raise ValueError("saved census has different partitions or size")
    else:
        rows = []
    counts = Counter()
    for i, mate in enumerate(mates):
        matrix = tensor[:,:,i]
        if mode == "write":
            matching, subset = witnesses(matrix)
            rows.append([hex(mate),matching,hex(subset)])
        else:
            encoded, matching, packed = rows[i]
            if int(encoded,16) != mate:
                raise ValueError("physical mate changed")
            subset = int(packed,16)
        deficit = check(matrix,matching,subset)
        counts[mate in independent, deficit] += 1
    if mode == "write":
        data = json.dumps([header,rows],separators=(",",":")).encode()
        output.write_bytes(gzip.compress(data,mtime=0))
    histogram = Counter()
    for (_,d),n in counts.items():
        histogram[d] += n
    print("pin",pair,"base colors",q,"columns",len(mates),"independent",len(independent),
          "zero excess independent/dependent",counts[True,0],counts[False,0],
          "total colors", sorted((q+d,n) for d,n in histogram.items()), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["write","verify"])
    parser.add_argument("--third", type=int, nargs=2, default=(7, 9))
    parser.add_argument("--pin", type=int, nargs=2, action="append")
    parser.add_argument("--session", type=int, default=54)
    args = parser.parse_args()
    for pair in args.pin or [(10,11),(15,41)]:
        census(pair, args.mode, args.third, args.session)
