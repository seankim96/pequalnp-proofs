"""Translate anchored receiver CNFs to binary selectors on all rows, including neighbors."""
import argparse
from collections import defaultdict
from hashlib import sha256
from pathlib import Path

from order3_case35_independent_projection import load


def paths(labels, prefix=()):
    if len(labels) == 1:
        yield labels[0], prefix
        return
    mid = len(labels) // 2
    yield from paths(labels[:mid], (*prefix, False))
    yield from paths(labels[mid:], (*prefix, True))


def translate(source, target):
    rows, _, _, clauses = load(source)
    guards = {}
    row_of = {}
    decoders = []
    bit_count = 0
    for i, row in enumerate(rows):
        depth = (len(row) - 1).bit_length()
        decoder = [None] * (1 << depth)
        for label, prefix in paths(row):
            row_of[label] = i
            guards[label] = tuple(-(bit_count + j) if bit else bit_count + j
                                  for j, bit in enumerate(prefix, 1))
            for word in range(1 << depth):
                if all(bool(word >> k & 1) == b for k, b in enumerate(prefix)):
                    assert decoder[word] is None
                    decoder[word] = label
        assert set(decoder) == set(row)
        decoders.append(decoder)
        bit_count += depth

    conflicts = defaultdict(set)
    masks = defaultdict(list)
    starts = [0]
    for row in rows:
        starts.append(starts[-1] + (len(row) - 1).bit_length())
    output = []
    for clause in clauses:
        if min(clause) > 0:
            continue
        x, y = sorted(-v for v in clause)
        i, j = row_of[x], row_of[y]
        key = (i, j)
        conflicts[key].add((x, y))
        binary_clause = guards[x] + guards[y]
        output.append(binary_clause)
        # Recover the forbidden local words from actual DIMACS literals.
        def falsifiers(index):
            lo, hi = starts[index:index + 2]
            bits = [(abs(v) - lo - 1, v < 0) for v in binary_clause if lo < abs(v) <= hi]
            return [w for w in range(len(decoders[index]))
                    if all(bool(w >> k & 1) == b for k, b in bits)]
        masks[key].append((falsifiers(i), falsifiers(j)))

    for (i, j), expected in conflicts.items():
        forbidden = {(u, v) for us, vs in masks[i, j] for u in us for v in vs}
        for u, x in enumerate(decoders[i]):
            for v, y in enumerate(decoders[j]):
                assert ((u, v) in forbidden) == ((x, y) in expected)
    data = [f"p cnf {bit_count} {len(output)}"]
    data.extend(" ".join(map(str, (*c, 0))) for c in output)
    raw = ("\n".join(data) + "\n").encode()
    target.write_bytes(raw)
    print(source.stem, len(row_of), bit_count, len(clauses), len(output),
          len(conflicts), sha256(raw).hexdigest(), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    for idx in (87, 188, 201):
        name = f"receiver-{idx}.cnf"
        translate(args.directory / name, args.output / name)
