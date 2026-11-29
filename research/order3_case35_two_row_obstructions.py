"""Audit minimal row witnesses against the prefix wires of case 35 at checkpoint 80."""
from collections import Counter
from functools import lru_cache
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_masked_point_pairs import dominates, prefix_sources

POS = (1 << 52) - 1
NEG = ((1 << 468) - 1) << 52


def witness(donor, target, guard):
    """Return row indices, preferring a single row that rules out both choices."""
    missing = POS & target & ~donor
    leaking = NEG & ~target & donor & guard
    single = missing | leaking
    if single:
        return ((single & -single).bit_length() - 1,)
    positive = POS & target & donor & ~guard
    negative = NEG & ~target & donor & ~guard
    if positive and negative:
        return tuple((mask & -mask).bit_length() - 1 for mask in (positive, negative))
    return ()


def minimum_row_set(mismatches):
    """Branch on a shortest unsatisfied clause after removing implied ones."""
    minimal = []
    for clause in sorted(mismatches, key=lambda m: (m.bit_count(), m)):
        if not clause:
            raise ValueError("at least one replacement works on every row")
        if not any(other & clause == other for other in minimal):
            minimal.append(clause)

    @lru_cache(None)
    def solve(remaining):
        if not remaining:
            return 0
        options = remaining[0]
        best = None
        while options:
            bit = options & -options
            options ^= bit
            chosen = bit | solve(tuple(c for c in remaining if not c & bit))
            if best is None or chosen.bit_count() < best.bit_count():
                best = chosen
        return best

    selected = solve(tuple(minimal))
    assert all(clause & selected for clause in mismatches)
    return [i for i in range(520) if selected >> i & 1], len(minimal)


def main():
    path = Path(__file__).parent / 'results/case35-h19-1-19-mask2-postmask-frontier-80.json.gz'
    independent, dependent = frontier(path, 'bdf754c9438d1a37a18cd99db048b4ac1c017b2ce2cfd277475f15cb3c7cdecd')
    sources = prefix_sources()
    guard = sources[32]
    sources = [*sources, sources[1] | (sources[19] & guard)]
    counts = Counter()
    mismatches = set()
    opposed_witnesses = []
    for target in sorted(independent | dependent):
        for i, donor in enumerate(sources):
            rows = witness(donor, target, guard)
            raw, masked = donor, donor & guard
            for d in (raw, masked):
                mismatches.add((POS & target & ~d) | (NEG & d & ~target))
            supplied = dominates(raw, target) or dominates(masked, target)
            assert supplied == (not rows)
            if rows:
                selected = sum(1 << row for row in rows)
                assert all(not dominates(d & selected, target & selected) for d in (raw, masked))
                for row in rows:
                    subset = selected ^ (1 << row)
                    assert any(dominates(d & subset, target & subset) for d in (raw, masked))
                if len(rows) == 2:
                    opposed_witnesses.append((i, hex(target), rows))
            counts[len(rows)] += 1
    selected, minimal = minimum_row_set(mismatches)
    print('distinct / inclusion-minimal clauses', len(mismatches), minimal)
    print('minimum simultaneous row set', len(selected), selected)
    print('target columns, donor wires', len(independent | dependent), len(sources))
    print('supplied / one-row / two-row', *(counts[k] for k in range(3)))
    for wire, target, rows in opposed_witnesses:
        print('necessary pair (wire, target, rows)', wire, target, rows)


if __name__ == '__main__':
    main()
