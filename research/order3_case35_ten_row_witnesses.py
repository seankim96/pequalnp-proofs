"""Replay the exact ten-row cost of distinguishing all five forced OR layouts."""
from functools import lru_cache
from pathlib import Path

from order3_case35_receiver_menu import observations

WIRES = (14, 16, 18, 19, 23)
ROWS = (5, 14, 16, 22, 25, 41, 48, 91, 369, 486)
# Required witness wire and a specific competing layout. Order fixes Lean bit labels.
PAIRS = [
    (23, (0, 0, 0)), (14, (0, 0, 0)), (18, (0, 0, 0)), (16, (0, 0, 0)),
    (19, (0, 0, 0)), (14, (14, 30, 1)), (14, (14, 36, 1)), (14, (14, 37, 1)),
    (14, (14, 38, 1)), (18, (0, 18, 0)), (16, (0, 16, 0)), (14, (0, 14, 0)),
    (19, (0, 19, 0)), (23, (0, 23, 0)), (19, (0, 39, 2)), (23, (23, 26, 1)),
    (16, (16, 26, 1)), (16, (0, 6, 0)), (14, (0, 2, 0)),
]


def main():
    table = observations()
    neg = ((1 << 468) - 1) << 52

    def conflict(k, p):
        return (table[0, k, 2][1] ^ neg) & ~(table[p][1] ^ neg)

    all_conflicts = {conflict(k, p) for k in WIRES for p in table if p != (0, k, 2)}
    chosen = sum(1 << r for r in ROWS)
    if len(set(ROWS)) != 10 or any(not (x & chosen) for x in all_conflicts):
        raise ValueError("ten-row upper witness fails")
    core = [conflict(k, p) for k, p in PAIRS]
    if any(not any((x & c) == c for c in core) for x in all_conflicts):
        raise ValueError("core misses a donor comparison")

    patterns = {sum(1 << j for j, x in enumerate(core) if (x >> r) & 1) for r in range(520)}
    maximal = sorted(x for x in patterns if not any(x != y and (x & y) == x for y in patterns))
    # A row can always be replaced by a maximal row of equal cost.
    # Multiplicities of those rows then satisfy exactly these Lean hypotheses.
    names = [f"r{i}" for i in range(len(maximal))]
    statement = "∀ (" + " ".join(names) + " : Nat),\n"
    for bit in range(len(core)):
        terms = [n for n, x in zip(names, maximal) if (x >> bit) & 1]
        statement += "    1 ≤ " + " + ".join(terms) + " →\n"
    statement += "    10 ≤ " + " + ".join(names) + "\n"
    file = Path(__file__).with_name("statements") / "PlaneReceiverTenRowLowerBound.txt"
    if file.read_text() != statement:
        raise ValueError("computed incidence differs from the checked statement")

    @lru_cache(None)
    def minimum(remaining):
        if not remaining:
            return 0
        pivot = remaining & -remaining
        return 1 + min(minimum(remaining & ~x) for x in maximal if x & pivot)

    opt = minimum((1 << len(core)) - 1)
    if opt != len(ROWS):
        raise ValueError("exhaustive optimum disagrees with witness")
    print("donor comparisons, distinct conflict sets, core constraints",
          len(WIRES) * (len(table) - 1), len(all_conflicts), len(core))
    print("row patterns, maximal patterns, exact optimum", len(patterns), len(maximal), opt)
    print("zero-based boundary rows", list(ROWS))


if __name__ == "__main__":
    main()
