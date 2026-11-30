"""Replay wire-30 target minimization and the earlier wire-pair implications."""
from itertools import combinations
from pathlib import Path

from order3_case35_joint_profile_minimum import families
from order3_case35_mask_three_profile_minimum import FRONTIERS, frontier_path, inclusion_minimal
from order3_case35_two_row_obstructions import NEG, POS, frontier, minimum_row_set, prefix_sources


def main():
    directory = Path(__file__).resolve().parent / "results"
    checkpoint, digest, _ = FRONTIERS[30]
    left, right = frontier(frontier_path(directory, 30, checkpoint), digest)
    targets = sorted(left | right)
    wires = prefix_sources()
    guard = wires[32]
    outputs = {d for w in [*wires, wires[30] | (wires[19] & guard)] for d in (w, w & guard)}
    comparisons = [{(POS & t & ~d) | (NEG & d & ~t) for d in outputs} for t in targets]
    minimal = set(inclusion_minimal(set.union(*comparisons)))
    old, _ = families(directory, range(21, 28))
    historical = {w: set(inclusion_minimal(rows)) for w, rows in old.items()}

    def implies(rows):
        return all(any(p & m == p for p in rows) for m in minimal)

    assert not any(implies(rows) for rows in historical.values())
    pairs = [(i, j) for i, j in combinations(historical, 2) if implies(historical[i] | historical[j])]
    assert len(pairs) == 16 and (21, 27) in pairs
    print("wire pairs implying every wire-30 mask", pairs)

    # The complement of any lost minimal mask hits every retained mask.
    providers = {sum(1 << i for i, rows in enumerate(comparisons) if m in rows) for m in minimal}
    fixed = {p.bit_length() - 1 for p in providers if p.bit_count() == 1}
    free = sorted(set(range(len(targets))) - fixed)
    witness, _ = minimum_row_set(providers)
    for count in range(len(free) + 1):
        solutions = []
        for additions in combinations(free, count):
            chosen = fixed.union(additions)
            preserved = set.union(*(comparisons[i] for i in chosen))
            if minimal <= preserved:
                assert set(inclusion_minimal(preserved)) == minimal
                solutions.append(additions)
        if solutions:
            assert len(fixed) + count == len(witness) == 24
            assert solutions == [(25,)]
            print("ascending target indices, zero-based; mandatory", sorted(fixed))
            print("minimum target count / optimal cores / additions", len(witness), len(solutions), solutions)
            return
    raise AssertionError("full family must suffice")


if __name__ == "__main__":
    main()
