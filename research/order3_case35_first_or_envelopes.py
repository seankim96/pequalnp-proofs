"""Upper envelopes for case 35's first OR when preceding ANDs are free."""
import argparse
import gzip
import json
from itertools import combinations_with_replacement
from pathlib import Path

from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS


def dominates(a, b):
    """At least b on positive rows, at most b on negative rows."""
    return not (b & FLAGS & ~a or a & ~FLAGS & ~b)


def canonical_terms(bank):
    terms = set()
    for w in bank:
        terms.update([w] + [s & w for s in terms])
    groups = {}
    for w in terms:
        flags = w & FLAGS
        groups[flags] = groups.get(flags, w) & w
    assert set(groups.values()) <= terms
    assert all(dominates(groups[w & FLAGS], w) for w in terms)
    return terms, set(groups.values())


def run():
    base = list(parent_pool())
    terms, old = canonical_terms(base)
    paid = base[12] | base[42]
    _, granted = canonical_terms(base + [paid])
    unions = {a | b for a, b in combinations_with_replacement(old, 2)}
    covered = {u for u in unions if any(dominates(w, u) for w in granted)}
    pending = unions - covered
    maximal = sorted(u for u in pending if not any(v != u and dominates(v, u) for v in pending))
    assert all(any(dominates(v, u) for v in maximal) for u in pending)
    print("physical-bank conjunctions / canonical terms / OR envelopes",len(terms),len(old),len(unions))
    print("covered by grant / residual / maximal",len(covered),len(pending),len(maximal))
    return maximal


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--archive", type=Path)
    args = ap.parse_args()
    maximal = run()
    if args.archive:
        args.archive.write_bytes(gzip.compress(json.dumps(list(map(hex,maximal)),
                                               separators=(",", ":")).encode(),mtime=0))
