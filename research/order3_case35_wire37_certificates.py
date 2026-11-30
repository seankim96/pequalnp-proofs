"""Replay the integer, fractional and subfamily minima on the guarded wire-37 frontier."""
from collections import Counter
from itertools import combinations
from pathlib import Path

from order3_case35_mask_three_profile_minimum import inclusion_minimal
from order3_case35_two_row_obstructions import NEG, POS, frontier, prefix_sources


def main():
    root = Path(__file__).resolve().parent
    independent, dependent = frontier(
        root / 'results/case35-h19-19-37-mask1-postmask-frontier-106.json.gz',
        '60136beadcaa1e2924b03d19543fd3434470beb20aba255d4ac898e56b3fb35f')
    targets = sorted(independent | dependent)
    wires = prefix_sources()
    guard = wires[32]
    donors = [*wires, wires[37] | (wires[19] & guard)]
    outputs = [v for donor in donors for v in (donor, donor & guard)]
    comparisons = [[(POS & t & ~out) | (NEG & out & ~t) for out in outputs] for t in targets]
    physical = set().union(*comparisons)
    minimal = inclusion_minimal(physical)
    module = root.parent / 'lean/PEqualNP/Research/PlaneCase35WireThirtySevenProfileMinimum.lean'
    literals = module.read_text().split('let raw : List Nat := [', 1)[1].split(']', 1)[0]
    assert tuple(int(token.strip(), 16) for token in literals.split(',')) == minimal
    fixed = sum(m for m in minimal if m.bit_count() == 1)
    residual = [m for m in minimal if m.bit_count() > 1]
    assert fixed.bit_count() == 28 and all(not m & fixed for m in residual)
    assert all(a & b for a, b in combinations(residual, 2))
    triples = [group for group in combinations(residual, 3) if not group[0] & group[1] & group[2]]
    assert len(triples) == 1
    # Half weight on each of three rows hits every residual mask to weight one.
    # Half weight on each mask of an empty-intersection triple loads each row by at most one.
    half_rows = sum(1 << r for r in (25, 40, 265))
    assert not fixed & half_rows and all((m & half_rows).bit_count() >= 2 for m in residual)
    assert all(m & fixed or (m & half_rows).bit_count() >= 2 for m in physical)
    print('targets / comparisons / distinct / minimal', len(targets), len(targets)*len(outputs),
          len(physical), len(minimal))
    print('integer packing / fractional optimum / integer cover', 29, '59/2', 30)
    print('smallest comparison support / minimal-mask supports', 31, len(triples))
    print('first empty-intersection triple (zero-based minimal-mask indices)',
          [minimal.index(m) for m in triples[0]])
    for mask in triples[0]:
        generators = [(i, j // 2, j % 2) for i, row in enumerate(comparisons)
                      for j, value in enumerate(row) if value == mask]
        print('minimal-mask index / (target, donor, guarded)', minimal.index(mask), generators)
    # Preserving every suite requires retaining a generator of each minimal mask.
    providers = {frozenset(i for i, row in enumerate(comparisons) if mask in row)
                 for mask in minimal}
    essential = set().union(*(p for p in providers if len(p) == 1))
    choices = sorted((sorted(p) for p in providers if not p & essential))
    assert choices == [[24, 29], [29, 30]]
    shared = set.intersection(*map(set, choices))
    assert shared == {29}
    assert all(p & (essential | shared) for p in providers)
    print('target core preserving all suites: forced indices / remaining choices',
          sorted(essential), choices)
    print('unique minimum target core (sorted unsigned target indices)', sorted(essential | shared))
    # Tightness of the three dual inequalities forces half a unit of mass in
    # each pairwise intersection. With three extra rows this fixes every weight.
    a, b, c = triples[0]
    classes = [[r for r in range(520) if intersection >> r & 1]
               for intersection in (a & b, a & c, b & c)]
    incidence = [sum(1 << i for i, m in enumerate(residual) if m >> r & 1)
                 for r in range(520)]
    full = (1 << len(residual)) - 1
    fractional_triples = [(i, j, k) for i in classes[0] for j in classes[1] for k in classes[2]
                          if (incidence[i] & incidence[j]) | (incidence[j] & incidence[k])
                          | (incidence[k] & incidence[i]) == full]
    assert (40, 25, 265) in fractional_triples
    print('pairwise intersection sizes / sparsest fractional supports',
          [len(group) for group in classes], len(fractional_triples))
    # Every remaining candidate for an optimal suite is a pair outside the forced rows.
    available = [r for r in range(520) if not fixed >> r & 1]
    pairs = [(a,b) for a,b in combinations(available,2)
             if all(m & ((1 << a) | (1 << b)) for m in residual)]
    # Cross-check each possible anchor by intersecting the masks it misses.
    alternatives = {}
    for anchor in available:
        common = (1 << 520) - 1
        for m in residual:
            if not m >> anchor & 1:
                common &= m
        if common:
            alternatives[anchor] = common
    recovered = {tuple(sorted((anchor, row))) for anchor, common in alternatives.items()
                 for row in available if row != anchor and common >> row & 1}
    assert recovered == set(pairs)
    assert pairs
    a, b = pairs[0]
    suite = fixed | (1 << a) | (1 << b)
    assert suite.bit_count() == 30 and all(m & suite for m in physical)
    print('optimal suites / optional rows in union', len(pairs), len({r for p in pairs for r in p}))
    print('optimal suites by negative-row count', sorted(Counter((a>=52)+(b>=52) for a,b in pairs).items()))
    print('positive anchor / admissible positive and negative partners',
          [(r, (m & POS).bit_count(), (m & NEG).bit_count()) for r, m in alternatives.items() if r < 52])
    print('first optimal suite', [i for i in range(520) if suite >> i & 1])


if __name__ == '__main__':
    main()
