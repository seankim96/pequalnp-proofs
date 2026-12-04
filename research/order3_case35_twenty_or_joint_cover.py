"""Audit the two paid ORs against all rows tight for the 18 remaining ORs."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path

from order3_case35_rank3_third_or import PARENT, digest, unions
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant_search import extend_terms
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_joint_pivots import canonical_cover, direct_cover


def census():
    parent = json.loads(gzip.decompress(PARENT.read_bytes()))
    bank = tuple(parent_pool())
    base = (*bank, bank[28] | bank[34])
    seconds = unions(set(base) | {w & bank[32] for w in base})
    assert digest(seconds) == parent["ordered_seconds_sha256"]
    solvers = {r:cover_solver(base,r) for r in range(468)}
    costs = {r:solve(FLAGS) for r,solve in solvers.items()}
    assert max(costs.values()) == 19
    candidates = [r for r,c in costs.items() if c == 19]
    _, terms = canonical_terms(base)
    excluded = []
    remaining = []
    distribution = Counter()
    for i in parent["remaining_indices"]:
        word = seconds[i]
        ext = (*base, word)
        tight = []
        for r in candidates:
            # Adding a word can only lower an old minimum. It is usable
            # exactly at rows where it evaluates to false.
            c = (19 if (word >> (52+r)) & 1 else min(19, 1+solvers[r](FLAGS & ~word)))
            assert c == cover_solver(ext, r)(FLAGS)
            if c == 19:
                tight.append(r)
        if tight:
            forbidden = sum(1 << (52+r) for r in tight)
            # Group actual conjunctions by their positive support. In each
            # group their intersection is an attainable strongest member.
            new_terms = extend_terms(terms, word)
            c = canonical_cover(t for t in new_terms if not t & forbidden)(FLAGS)
            # Independent recurrence selects a false factor for each pivot,
            # then covers the flags in lowest-uncovered-bit order.
            assert c == direct_cover(ext, tight)(FLAGS)
        else:
            c = None
        distribution[c] += 1
        if c is not None and c > 19:
            excluded.append(dict(rank=i, tight=tight, minimum=c))
        else:
            remaining.append(i)
    return dict(parent=PARENT.name, first=[28,34], second_choices=len(seconds),
                parent_remaining=len(parent["remaining_indices"]), residual_or_budget=18,
                positives=52, negatives=468, possible_tight=candidates,
                minima={str(k):v for k,v in distribution.items()},
                excluded=excluded, remaining_indices=remaining)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", type=Path)
    ap.add_argument("--verify", type=Path)
    args = ap.parse_args()
    record = census()
    if args.write:
        args.write.write_bytes(gzip.compress(json.dumps(record,separators=(",", ":")).encode(),mtime=0))
    if args.verify:
        assert record == json.loads(gzip.decompress(args.verify.read_bytes()))
    print(record["minima"], "newly excluded",len(record["excluded"]),
          "remaining",len(record["remaining_indices"]), record["remaining_indices"][:3])
