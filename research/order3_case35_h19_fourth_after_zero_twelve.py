"""Enumerate fourth OR columns that can still precede a sixth ordinary AND."""
import csv
import gzip
import json
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path

from order3_case35_h19_masked_point_pairs import dominates, guard_unions, prefix_sources

ROOT = Path(__file__).parent / "results"


def census(supplied=None):
    data = gzip.decompress((ROOT / "case35-h19-0-12-sixth-frontier-49.json.gz").read_bytes())
    if sha256(data).hexdigest() != "6668540e7e91efd1487272103df0f705589ed31210fa53469ecae45b34548000":
        raise ValueError("unexpected parent frontier")
    bags = json.loads(data)
    ind, dep = ({int(v, 16) for v in bags[k]} for k in ("independent", "dependent"))
    prefix = prefix_sources()
    guard = prefix[32]
    old = [*prefix, prefix[0] | prefix[12]]
    free = set(old) | {w & guard for w in old}
    choices = guard_unions(old)
    left = {y: set() for y in choices}
    right = {y: set() for y in choices}

    def supplies(w, p):
        return dominates(w, p) or dominates(w & guard, p)

    for y, z in combinations_with_replacement(choices, 2):
        p = y & z
        if p in ind and not supplies(y, p) and not supplies(z, p):
            left[y].add(p)
            left[z].add(p)

    @lru_cache(None)
    def old_products(z):
        return {p for w in old if (p := z & w) in dep and not supplies(z, p)}

    dependent_pairs = dependent_triples = 0
    for y in choices:
        yg = y & guard
        zs = {a | b for a in (y, yg) for b in free | {y, yg}}
        dependent_pairs += len(zs)
        for z in zs:
            ps = old_products(z)
            p = y & z
            if p in dep and not supplies(z, p):
                ps = ps | {p}
            hits = {p for p in ps if not supplies(y, p)}
            dependent_triples += len(hits)
            right[y].update(hits)
    if (len(choices), dependent_pairs, dependent_triples) != (2712, 342236, 1147):
        raise ValueError("enumeration differs from parent counts")
    if set.union(*left.values()) != ind or set.union(*right.values()) != dep:
        raise ValueError("enumeration differs from parent product sets")

    if supplied is not None:
        kept = {p for p in ind | dep if not supplied(p)}
        for y in choices:
            left[y].intersection_update(kept)
            right[y].intersection_update(kept)

    # A replacement OR must fit the same ordinary slot without requiring a new
    # physical guard read. Both operands of these witnesses are already wires.
    raw = {}
    for i, j in combinations_with_replacement(range(len(old)), 2):
        raw.setdefault(old[i] | old[j], (i, j))
    prior = [(i, w) for i, w in enumerate(old) if i != 32]
    closed = {y for y in choices if not (left[y] or right[y])}
    earlier = {y: next((i for i, w in prior if dominates(w, y)), None) for y in choices}
    closed.update(y for y in choices if earlier[y] is not None)
    safe = sorted(set(raw) & closed)
    open_raw = set(raw) - closed
    maximal = sorted(w for w in open_raw if not any(w != u and dominates(u, w) for u in raw))
    rows = []
    residual = set()
    for y in choices:
        rem = left[y] | right[y]
        witness = ""
        if not rem:
            status = "empty"
        elif earlier[y] is not None:
            status, witness = "earlier", str(earlier[y])
        else:
            donor = next((u for u in safe if dominates(u,y)), None)
            if donor is not None:
                status, witness = "closed-OR", str(raw[donor])
            else:
                donor = next((u for u in maximal if u != y and dominates(u,y)), None)
                if donor is not None:
                    status, witness = "reduce-to-open-OR", str(raw[donor])
                else:
                    status = "representative"
                    residual.update(rem)
        rows.append((hex(y), len(left[y]), len(right[y]), len(rem), status, witness))
    print(Counter(r[4] for r in rows), "remaining representative products", len(residual))
    return rows, residual


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path)
    parser.add_argument("--frontier", type=Path)
    args = parser.parse_args()
    rows, residual = census()
    if args.csv:
        with args.csv.open("w", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(("fourth_column", "independent", "dependent", "union", "status", "witness"))
            writer.writerows(rows)
    if args.frontier:
        args.frontier.write_bytes(gzip.compress(json.dumps(sorted(map(hex, residual)), separators=(",", ":")).encode(),mtime=0))
