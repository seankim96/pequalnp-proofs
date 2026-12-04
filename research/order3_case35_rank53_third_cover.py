"""Classify third OR envelopes after OR(28,34), OR(12,42), with ANDs free."""
import argparse
import gzip
import json
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant_search import extend_terms
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_joint_pivots import canonical_cover, direct_cover
from order3_case35_rank3_third_or import digest, unions


def census(third=None, later=(), *, second_rank=53, first_rank=None):
    b = tuple(parent_pool())
    first = b[28] | b[34] if first_rank is None else unions(set(b) | {w & b[32] for w in b})[first_rank]
    base = (*b, first)
    secs = unions(set(base) | {w & b[32] for w in base})
    if first_rank is None:
        assert secs[53] == b[12] | b[42]
    bank = (*base, secs[second_rank])
    _, terms = canonical_terms(bank)
    limit = 18
    path = () if third is None else (third, *later)
    for rank in path:
        word = unions(terms)[rank]
        bank = (*bank, word)
        terms = extend_terms(terms, word)
        limit -= 1
    choices = unions(terms)
    excluded, remaining = screen_choices(bank, terms, choices, limit)
    return dict(second_rank=second_rank, first=[28,34] if first_rank is None else first_rank,
                second=[12,42] if first_rank is None and second_rank == 53 else None, third_rank=third, choice_count=len(choices),
                ordered_choices_sha256=digest(choices), residual_ors=limit-1,
                excluded=excluded, remaining_indices=remaining)


def screen_choices(bank, terms, choices, limit):
    sols = {r:cover_solver(bank,r) for r in range(468)}
    costs = {r:s(FLAGS) for r,s in sols.items()}
    assert max(costs.values()) > 1  # a separator must use a further OR
    relevant = [r for r,c in costs.items() if c >= limit]
    excluded, remaining = [], []
    for i,w in enumerate(choices):
        tight = []
        for r in relevant:
            c = costs[r] if w >> (52+r) & 1 else min(costs[r], 1 + sols[r](FLAGS & ~w))
            if c > limit:
                assert c == cover_solver((*bank,w),r)(FLAGS)
                excluded.append([i,"single",r,c])
                break
            if c == limit:
                tight.append(r)
        else:
            mask = sum(1 << (52+r) for r in tight)
            if tight:
                c = canonical_cover(t for t in extend_terms(terms,w) if not t & mask)(FLAGS)
                # Replay the joint minimum by selecting a false factor per pivot.
                if c > limit:
                    assert direct_cover((*bank,w),tight)(FLAGS) == c
                    excluded.append([i,"joint",tight,c])
                    continue
            remaining.append(i)
    return excluded, remaining



if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",type=Path)
    ap.add_argument("--verify",type=Path)
    ap.add_argument("--third",type=int)
    args=ap.parse_args()
    record=census(args.third)
    if args.write:
        args.write.write_bytes(gzip.compress(json.dumps(record,separators=(",", ":")).encode(),mtime=0))
    if args.verify:
        assert json.loads(gzip.decompress(args.verify.read_bytes())) == record
    print(record["choice_count"],len(record["excluded"]),len(record["remaining_indices"]),
          record["remaining_indices"][:4])
