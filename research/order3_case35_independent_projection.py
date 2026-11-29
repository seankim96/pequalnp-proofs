"""Eliminate an independent set of receiver rows from the anchored DIMACS model.

The reduced JSON has ordinary kept clauses and one disjunction per projected row.
Each alternative in that disjunction lists an original variable ID and the kept
bits that must all be false to choose it. The ID is a reconstruction label only.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path


def load(path):
    lines = path.read_text().splitlines()
    tag, fmt, count, nclauses = lines[0].split()
    assert (tag, fmt) == ("p", "cnf")
    clauses = []
    for line in lines[1:]:
        *clause, end = map(int, line.split())
        assert end == 0 and clause and all(0 < abs(v) <= int(count) for v in clause)
        clauses.append(tuple(sorted(clause)))
    assert len(clauses) == int(nclauses)
    rows = [c for c in clauses if min(c) > 0]
    owner = {v: i for i, row in enumerate(rows) for v in row}
    assert sum(map(len, rows)) == len(owner) == int(count)
    blockers = {v: [] for v in owner}
    adj = [0] * len(rows)
    for clause in clauses:
        if clause[0] > 0:
            continue
        assert len(clause) == 2 and max(clause) < 0
        x, y = (-v for v in clause)
        i, j = owner[x], owner[y]
        assert i != j
        blockers[x].append(y)
        blockers[y].append(x)
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return rows, adj, blockers, clauses


def project(path):
    rows, adj, blockers, clauses = load(path)
    best = ()
    best_weight = -1
    # Try each initial row, favoring many removed bits per lost compatible row.
    for first in range(len(rows)):
        chosen = [first]
        live = ((1 << len(rows)) - 1) & ~(adj[first] | (1 << first))
        while live:
            choices = (i for i in range(len(rows)) if live >> i & 1)
            winner = max(choices, key=lambda i: (len(rows[i]) * 10000 //
                         (1 + (adj[i] & live).bit_count()), -i))
            chosen.append(winner)
            live &= ~(adj[winner] | (1 << winner))
        weight = sum(len(rows[i]) for i in chosen)
        if weight > best_weight:
            best_weight = weight
            best = tuple(sorted(chosen))

    removed = {v for i in best for v in rows[i]}
    kept = [c for c in clauses if all(abs(v) not in removed for v in c)]
    blocks = [[[v, sorted(blockers[v])] for v in rows[i]] for i in best]
    # Expand the extension relation back into clauses. Exact multiset equality
    # audits all cross edges and untouched clauses, independent of greedy choices.
    rebuilt = Counter(kept)
    for block in blocks:
        rebuilt[tuple(v for v, _ in block)] += 1
        for v, neighbors in block:
            assert removed.isdisjoint(neighbors)
            for x in neighbors:
                rebuilt[tuple(sorted((-v, -x)))] += 1
    assert rebuilt == Counter(clauses)
    return {"kept_clauses": kept, "blocks": blocks}, len(blockers), len(rows), len(clauses)


def binary_dimacs(model):
    """Represent each eliminated row's choice by a private binary selector."""
    kept = model["kept_clauses"]
    old = sorted({abs(v) for clause in kept for v in clause})
    rename = {v: i for i, v in enumerate(old, 1)}
    nvars = len(old)
    encoded = [tuple(rename[v] if v > 0 else -rename[-v] for v in clause) for clause in kept]
    for block in model["blocks"]:
        depth = (len(block) - 1).bit_length()
        selectors = range(nvars + 1, nvars + depth + 1)
        nvars += depth
        # Prefix-free paths cover every selector word, including non-power-of-two palettes.
        def split(start, stop, path):
            if stop - start == 1:
                yield start, path
            else:
                mid = (start + stop) // 2
                yield from split(start, mid, (*path, False))
                yield from split(mid, stop, (*path, True))

        paths = list(split(0, len(block), ()))
        assert [index for index, _ in paths] == list(range(len(block)))
        for word in range(1 << depth):
            matches = [i for i, path in paths if all(bool(word >> j & 1) == bit
                                                      for j, bit in enumerate(path))]
            assert len(matches) == 1
        for index, path in paths:
            prefix = tuple(-v if bit else v for v, bit in zip(selectors, path))
            for x in block[index][1]:
                encoded.append((*prefix, -rename[x]))
    data = [f"p cnf {nvars} {len(encoded)}"]
    data.extend(" ".join(map(str, (*clause, 0))) for clause in encoded)
    return ("\n".join(data) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path, nargs="+")
    parser.add_argument("--emit", type=Path, help="existing directory for reduced JSON files")
    args = parser.parse_args()
    for path in args.cnf:
        model, nvars, nrows, nclauses = project(path)
        packed = json.dumps(model, separators=(",", ":")).encode()
        dimacs = binary_dimacs(model)
        if args.emit:
            (args.emit / (path.stem + "-binary.cnf")).write_bytes(dimacs)
            (args.emit / (path.stem + ".json")).write_bytes(packed)
        removed = sum(map(len, model["blocks"]))
        print(path.stem, "rows / projected rows / eliminated bits / kept bits / original clauses / kept clauses / reduced SHA256",
              nrows, len(model["blocks"]), removed, nvars - removed, nclauses,
              len(model["kept_clauses"]), sha256(packed).hexdigest())
        print("binary", dimacs.splitlines()[0].decode(), sha256(dimacs).hexdigest())


if __name__ == "__main__":
    main()
