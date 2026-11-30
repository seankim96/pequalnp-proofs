"""Replay inclusion tests and construct separating suites for the guarded wire-31 frontier."""
from functools import reduce
from itertools import combinations
from operator import and_
from pathlib import Path

from order3_case35_joint_profile_minimum import families
from order3_case35_mask_three_profile_minimum import inclusion_minimal
from order3_case35_two_row_obstructions import NEG, POS, frontier, minimum_row_set, prefix_sources


def smallest_separator(earlier, missed):
    # Every separating suite avoids at least one whole target mask.
    minimal = inclusion_minimal(earlier)
    choices = []
    for target in sorted(missed):
        rows, _ = minimum_row_set({a & ~target for a in minimal})
        choices.append((len(rows), rows, target))
    size, rows, target = min(choices)
    selected = sum(1 << row for row in rows)
    assert not selected & target and all(selected & a for a in earlier)
    return size, rows, target


def main():
    directory = Path(__file__).resolve().parent / 'results'
    path = directory / 'case35-h19-19-31-mask1-postmask-frontier-104.json.gz'
    left, right = frontier(path, '92a043cc6d8c538ca0e2d78d73ed6ba42064ad853ceae5d69d9a88645a17ade7')
    targets = left | right
    wires = prefix_sources()
    guard = wires[32]
    donors = [*wires, wires[31] | (wires[19] & guard)]
    full = {(POS & t & ~out) | (NEG & out & ~t)
            for t in targets for donor in donors for out in (donor, donor & guard)}
    required = inclusion_minimal(full)
    print('targets / comparisons / distinct / minimal', len(targets), len(targets) * len(donors) * 2,
          len(full), len(required))
    rows, _ = minimum_row_set(set(required))
    selected = sum(1 << r for r in rows)
    assert all(selected & m for m in full)
    forced = [m.bit_length() - 1 for m in required if m.bit_count() == 1]
    print('wire 31 / minimum / selected rows / forced singletons', len(rows), rows, sorted(forced))
    module = directory.parents[1] / 'lean/PEqualNP/Research/PlaneCase35WireThirtyOneOptimalSuites.lean'
    literal = module.read_text().split('let raw : List Nat := [', 1)[1].split(']', 1)[0]
    assert tuple(int(token.strip(), 16) for token in literal.split(',')) == required
    mandatory = sum(1 << r for r in forced)
    residual = [m for m in required if not mandatory & m]
    options = reduce(and_, residual)
    assert len(rows) == len(forced) + 1 and options == (1 << 2 | 1 << 3)
    print('residual clauses / all optimal additional rows', len(residual), [2, 3])
    baseline, _ = families(directory, [*range(21, 28), 30])
    # A row suite meeting an earlier mask also meets any mask containing it.
    reduced = {w: inclusion_minimal(old) for w, old in baseline.items()}
    supplied = {w: {m for m in required if any(a & m == a for a in old)}
                for w, old in reduced.items()}
    minimal = []
    for size in range(1, len(baseline) + 1):
        for choice in combinations(baseline, size):
            subset = set(choice)
            if any(old <= subset for old in minimal):
                continue
            if set.union(*(supplied[w] for w in choice)) == set(required):
                minimal.append(subset)
    print('irredundant sufficient wire families', [sorted(s) for s in minimal])
    older = inclusion_minimal(set.union(*baseline.values()))
    missing = [m for m in required if not any(a & m == a for a in older)]
    print('missing after all eight earlier wires', len(missing))
    for w in baseline:
        absent = set(required) - supplied[w]
        if not absent:
            continue
        size, rows, m = smallest_separator(baseline[w], absent)
        print('wire / missed clauses / exact separating minimum / witness / missed mask',
              w, len(absent), size, rows, hex(m))
    # Failure is downward closed under dropping earlier wires. The largest
    # minimum for a failing family is attained by a maximal failing family.
    maximal_failures = []
    for size in reversed(range(1, len(baseline) + 1)):
        for choice in combinations(baseline, size):
            subset = set(choice)
            if any(ok <= subset for ok in minimal) or any(subset <= old for old in maximal_failures):
                continue
            maximal_failures.append(subset)
    thresholds = []
    for choice in maximal_failures:
        unmet = set(required) - set.union(*(supplied[w] for w in choice))
        prior = set.union(*(baseline[w] for w in choice))
        size, rows, missed = smallest_separator(prior, unmet)
        if choice == {23, 26, 30}:
            assert unmet == {1 << 40}
            clauses = inclusion_minimal({a & ~missed for a in prior})
            fixed = sum(a for a in clauses if a.bit_count() == 1)
            remaining = [a for a in clauses if not fixed & a]
            # Four disjoint non-singleton obligations give a short lower bound.
            packing = next(group for group in combinations(remaining, 4)
                           if all(not (a & b) for a, b in combinations(group, 2)))
            assert fixed.bit_count() + len(packing) == size
            print('row 40 omitted / mandatory rows / disjoint additional masks',
                  fixed.bit_count(), [hex(a) for a in packing])
        thresholds.append(size)
        print('maximal failing family / exact separating minimum / witness',
              sorted(choice), size, rows)
    print('least uniform separating budget over all insufficient subfamilies', max(thresholds))


if __name__ == '__main__':
    main()
