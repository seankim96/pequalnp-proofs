"""Replay both signed 45-column instances and count the certified ordered pairs."""
from itertools import combinations_with_replacement
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import transpose
from order3_case35_grant_search import maximal
from order3_case35_initial_cover import FLAGS
from order3_case35_pivot_packings import verify_certificate


def covered_counts(bank, first, ranks, data):
    envelope = data["two_grant_bound"]
    cert = data["pivot_packings"][envelope["packing_source"]]
    pivots = [n for n, _ in cert["single"]]
    negative_mask = sum(1 << (52 + n) for n in pivots)
    first_options = [int(envelope["first_envelope"], 16), (1 << 520) - 1]
    second = int(envelope["second_envelope"], 16)
    rows = []
    for column in first_options:
        inputs = (*bank, column, second)
        verify_certificate(inputs, cert, 18)
        rows.append(([transpose(inputs, i) for i in range(52)],
                     [transpose(inputs, 52 + n) for n in pivots]))
    (p0, n0), (p1, n1) = rows
    statement = Path("research/statements/PlaneGrant1897TwoGrantBound.txt").read_text()
    assert statement.startswith(f"∀ full : Bool, let ps : List Nat := if full then {p1} else {p0}\n"
                                f"  let ns : List Nat := if full then {n1} else {n0}\n")
    def fits(word, bound):
        return (word & ~bound & FLAGS) == 0 and (bound & ~word & negative_mask) == 0

    out = {}
    for rank in ranks:
        if any(fits(first[rank], bound) for bound in first_options):
            _, terms = canonical_terms((*bank, first[rank]))
            seconds = maximal({a | b for a, b in combinations_with_replacement(terms, 2)})
            out[str(rank)] = [sum(fits(w, second) for w in seconds), len(seconds)]
    return out
