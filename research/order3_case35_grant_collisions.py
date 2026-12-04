"""Replay the six negative-pivot collision tests on ordered grants."""
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import transpose
from order3_case35_grant_search import maximal


def count_rank(job):
    bank, first, masks = job
    _, terms = canonical_terms((*bank, first))
    choices = maximal({a | b for a, b in combinations_with_replacement(terms, 2)})
    exposed = [(pivot, selected) for pivot, selected in masks
               if first & pivot or (first & selected).bit_count() < 2]
    matches = sum(any(w & pivot or (w & selected).bit_count() < 2
                      for pivot, selected in exposed) for w in choices)
    return [matches, len(choices)]


def replay(bank, grants, ranks, packs):
    positives, pivots, masks = [], [], []
    for key in sorted(packs, key=int):
        n = int(key)
        indices = packs[key]
        assert 0 <= n < 468 and indices == sorted(set(indices)) and len(indices) == 19
        assert all(0 <= i < 52 for i in indices)
        values = [transpose(bank, i) for i in indices]
        negative = transpose(bank, 52+n)
        assert all((x & y) & ~negative == 0 for x, y in combinations(values, 2))
        positives.append(values)
        pivots.append(negative)
        masks.append((1 << (52+n), sum(1 << i for i in indices)))
    statement = Path("research/statements/PlaneSixPivotGrantCollision.txt").read_text()
    assert statement.startswith(f"let rows : List (List Nat) := {positives}\n"
                                f"  let pivots : List Nat := {pivots}\n")
    assert len(pivots) == 6
    jobs = [(bank, grants[r], masks) for r in ranks]
    with ProcessPoolExecutor(4) as pool:
        return dict(zip(map(str, ranks), pool.map(count_rank, jobs), strict=True))


def previous_overlap(bank, grants, ranks, packs, prior):
    """Intersect the selected ordered pairs with the previous two-grant certificate."""
    bound = prior["two_grant_bound"]
    old_pivots = sum(1 << (52+n) for n, _ in prior["pivot_packings"][bound["packing_source"]]["single"])
    second_bound = int(bound["second_envelope"], 16)
    positive_mask = (1 << 52) - 1
    overlap = tested = 0
    for r in ranks:
        if str(r) not in bound["counts"]:
            continue
        _, terms = canonical_terms((*bank, grants[r]))
        seconds = maximal({a | b for a, b in combinations_with_replacement(terms, 2)})
        selected = [w for w in seconds if not ((w & ~second_bound & positive_mask)
                                                | (second_bound & ~w & old_pivots))]
        assert [len(selected), len(seconds)] == bound["counts"][str(r)]
        tested += len(selected)
        active = []
        for key, ids in packs.items():
            bit = 1 << (52+int(key))
            flags = sum(1 << i for i in ids)
            if grants[r] & bit or (grants[r] & flags).bit_count() <= 1:
                active.append((bit, flags))
        overlap += sum(any(w & bit or (w & flags).bit_count() <= 1 for bit, flags in active)
                       for w in selected)
    return [tested, overlap]
