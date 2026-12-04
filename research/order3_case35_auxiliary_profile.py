"""Audit arbitrary auxiliary-bit packing bounds and matching OR witnesses on the selected rows."""
from collections import Counter
from pathlib import Path

from order3_case35_grant1584_packing import transpose
from order3_case35_initial_cover import cover_solver


def verify_auxiliary_profile(bank, choices, data, recompute):
    profile = data["auxiliary_packing_profile"]
    cert = data["pivot_packings"][str(profile["source"])]
    points = profile["points"]
    pivot = profile["pivot"]
    assert cert["joint"] == points and len(set(points)) == len(points) == 19
    assert [n for n, _ in cert["single"]] == [pivot]
    mask = sum(1 << p for p in points)
    negative = 1 << (52 + pivot)
    rows = [transpose(bank, p) for p in points]
    assert len(set(rows)) == 19 and all(x < 2**44 for x in rows)
    neg_row = transpose(bank, 52 + pivot)
    assert neg_row < 2**44
    rank = data["packing"]["first"]
    statement = Path(f"research/statements/PlaneGrant{rank}AuxiliaryPacking.txt").read_text()
    assert statement.startswith(f"let rows : List Nat := {rows}\n  let pivot : Nat := {neg_row}\n")
    assert all(w & negative or (w & mask).bit_count() <= 1 for w in bank)
    singleton = profile["singleton_wires"]
    for p, w in zip(points, singleton, strict=True):
        assert bank[w] & (negative | mask) == 1 << p

    histogram = Counter()
    for word in choices:
        # Keep every uncovered point and just one point hit by a pivot-false helper.
        covered = word & mask if not word & negative else 0
        selected = (mask ^ covered) | (covered & -covered)
        assert word & negative or (word & selected).bit_count() <= 1
        lower = selected.bit_count() - 1
        terms = [bank[w] for p, w in zip(points, singleton) if not covered >> p & 1]
        if covered:
            terms.append(word)
        output = 0
        for term in terms:
            output |= term
        assert output & (mask | negative) == mask
        assert len(terms) - 1 == lower
        if recompute:
            assert cover_solver((*bank, word), pivot)(mask) == lower + 1
        histogram[lower] += 1
    assert histogram == {int(k): v for k, v in profile["or_histogram"].items()}
