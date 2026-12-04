"""Replay the two-AND obstruction and the matching witness on the three selected negatives."""
from functools import reduce
from itertools import combinations
from operator import and_, or_
from pathlib import Path

from order3_case35_grant1584_packing import transpose


def transfer(original, grants, ranks, certificate):
    rows = certificate["negative_rows"]
    indices = certificate["positive_triangle"]
    pack = certificate["or_packing"]
    assert len(set(rows)) == 3 and len(indices) == 3
    assert len(set(pack)) == len(pack) == 19
    assert all(0 <= p < 52 for p in indices + pack)
    and_ranks, joint_ranks = [], []
    for rank in ranks:
        bank = (*original, grants[rank])
        neg = [transpose(bank, 52 + n) for n in rows]
        if any(transpose(bank, p) & ~(neg[i] | neg[(i+1) % 3]) for i, p in enumerate(indices)):
            continue
        and_ranks.append(rank)
        points = [transpose(bank, p) for p in pack]
        if all(not (x & y & ~neg[0]) for x, y in combinations(points, 2)):
            joint_ranks.append(rank)
    return dict(two_and=and_ranks, eighteen_or_and_two_and=joint_ranks)


def audit(original, grants, data):
    cert = data["triangle_optimum"]
    rank = data["packing"]["first"]
    bank = (*original, grants[rank])
    terms = cert["witness_terms"]
    assert sorted(map(len, terms)) == [1] * 17 + [2, 2]
    assert all(0 <= i < len(original) for term in terms for i in term)
    truth = reduce(or_, (reduce(and_, (original[j] for j in term)) for term in terms))
    assert truth & ((1 << 52) - 1) == (1 << 52) - 1
    rows = cert["negative_rows"]
    assert sorted(rows) == [n for n in range(468) if not truth >> (52+n) & 1]
    outcome = transfer(original, grants, [rank, *data["remaining_indices"]], cert)
    assert outcome == cert["transfer"] and rank in outcome["eighteen_or_and_two_and"]
    pos = [transpose(bank, p) for p in range(52)]
    neg = [transpose(bank, 52+n) for n in rows]
    statement = Path(f"research/statements/PlaneGrant{rank}TriangleOptimum.txt").read_text()
    assert statement.startswith(f"let pos : List Nat := {pos}\n  let neg : List Nat := {neg}\n")
