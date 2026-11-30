"""Rebuild the wire-0 OR wire-43 comparisons and replay the row-9 sensitivity certificates."""
from collections import Counter
from functools import reduce
from itertools import combinations, product
from math import prod
from operator import and_
from pathlib import Path

from order3_case35_mask_three_profile_minimum import inclusion_minimal
from order3_case35_two_row_obstructions import NEG, POS, frontier, minimum_row_set, prefix_sources


def rows(mask):
    return [i for i in range(520) if mask >> i & 1]


def census(masks, blocks, forbidden):
    reduced = inclusion_minimal(m & ~forbidden for m in masks)
    blocks = [m & ~forbidden for m in blocks]
    assert all(blocks) and all(not a & b for a, b in combinations(blocks, 2))
    fixed = sum(m for m in blocks if m.bit_count() == 1)
    free = [rows(m) for m in blocks if m.bit_count() > 1]
    residual = [m for m in reduced if not fixed & m]
    suites = []
    for selection in product(*free):
        extra = sum(1 << i for i in selection)
        if all(extra & m for m in residual):
            suites.append(fixed | extra)
    assert suites and all(s.bit_count() == len(blocks) for s in suites)
    print('forbidden / lower bound / equality candidates / optimum suites', rows(forbidden),
          len(blocks), prod(map(len, free)), len(suites))
    print('negative row count distribution', sorted(Counter((s & NEG).bit_count() for s in suites).items()))
    print('rows shared by every optimum', rows(reduce(and_, suites)))
    # The positive-only masks give the minimum positive spend with negative rows free.
    positives, _ = minimum_row_set([m for m in reduced if not m & NEG])
    print('minimum positive rows with all negative rows available', len(positives))
    pure = inclusion_minimal(m & POS for m in reduced)
    if pure[0]:
        pos_only, _ = minimum_row_set(pure)
        assert all(m & sum(1 << r for r in pos_only) for m in masks)
        print('minimum positive-only suite', len(pos_only), pos_only)
    else:
        print('positive-only suite infeasible: a mask has no positive row')
    # Every optimum must take exactly one row from each disjoint block.
    # Determine the attainable boundary, including the positive-only case.
    for n in sorted({(s & NEG).bit_count() for s in suites}):
        witness = next(s for s in suites if (s & NEG).bit_count() == n)
        print('optimum example (positive, negative)', rows(witness & POS), rows(witness & NEG))
    return suites


def joint_support(minimal):
    """Verify the fewest comparisons certifying both suite sizes at once."""
    fixed = sum(m for m in minimal if m.bit_count() == 1)
    residual = [m for m in minimal if not m & fixed]
    assert len(residual) + fixed.bit_count() == len(minimal)
    # These two packings share three residual masks. Their union and the
    # singleton requirements suffice for both lower bounds.
    full = [1, 4, 10, 14, 20, 24]
    without_nine = [0, 1, 5, 6, 10, 13, 16, 24, 27]
    for indices, forbidden in [(full, 0), (without_nine, 1 << 9)]:
        blocks = [residual[i] & ~forbidden for i in indices]
        assert all(blocks) and all(not a & b for a, b in combinations(blocks, 2))
    upper = set(full) | set(without_nine)
    # Each counterexample has at most five additional rows, or at most eight
    # when row 9 is forbidden. To rule it out, select a residual mask it misses.
    witnesses = [
        (0x1001012010001005, True),
        (0x4000001010000000201, False),
        (0x4001001010010010005, True),
        (0x4001001012010010001, True),
        (0x4001001010010011001, True),
        (0x1001012010010005, True),
        (0x20000000000000000000000000000000000000000000000002010000204, False),
        (0x1001010010011005, True),
        (0x10000000000000000000000000000000000000000000000001002010011005, True),
        (0x10000000000000000000000000000000000000000000000000012010011005, True),
        (0x1001012010011001, True),
        (0x1012010011005, True),
        (0x20000000000000000000000000000000000000004000000002010000200, False),
        (0x20000000000000000000000000000000000000000000000002010001200, False),
        (0x1010010000201, False),
        (0x200000000000000000000000000000000000000000001002010011005, True),
        (0x200000000000000000000000000000000000000000000012010011005, True),
        (0x20000000000000000000000000000000000000004000000000010000204, False),
        (0x10000000000000000001000000000000000000000001002010011004, True),
        (0x20000000000000000000000000000000000000000000000000010001204, False),
        (0x100001012010011004, True),
        (0x200000000000000000000000001001012010010004, True),
        (0x1001012010011004, True),
        (0x10000000000000000000000000000000000000001000002010011005, True),
        (0x10000000000000000000000000000000000000000000000001012010011004, True),
        (0x4000001010010000200, False),
        (0x20000000000000000000000000000000000000004000000000010001200, False),
        (0x200000000000000000000000100001010010011004, True),
        (0x2000000000000000000000000000000000000000001012010011004, True),
        (0x80000000000008000000000000000001012010010004, True),
        (0x80000000000008000000000000000001012010011000, True),
        (0x80000000000000000000000000000001012010011004, True),
        (0x100000000000000000001012010011004, True),
        (0x4000000010010000201, False),
        (0x4000001000010000201, False),
        (0x10000000000000081012010010004, True),
        (0x10000000000000081012010011000, True),
        (0x2010001208, False)
    ]
    obligations = set()
    for suite, excludes_nine in witnesses:
        assert not suite & fixed
        if excludes_nine:
            assert not suite & (1 << 9) and suite.bit_count() <= 8
        else:
            assert suite.bit_count() <= 5
        failed = sum(1 << i for i, m in enumerate(residual) if not suite & m)
        assert failed
        obligations.add(failed)
    selected, _ = minimum_row_set(obligations)
    assert len(selected) == len(upper) == 12
    print('joint minimum comparison support / singleton masks / residual masks / witnesses',
          fixed.bit_count()+len(upper), fixed.bit_count(), len(upper), len(witnesses))
    print('one minimum residual support (indices within the residual list)', sorted(upper))


def main():
    root = Path(__file__).resolve().parent
    independent, dependent = frontier(
        root / 'results/case35-h19-0-43-mask0-postmask-frontier-108.json.gz',
        '902173539d189a9c7c885a1065f1984bf60e5cc461795330b5825726d4c40d85')
    targets = independent | dependent
    wires = prefix_sources()
    donors = [*wires, wires[0] | wires[43]]
    outputs = [v for donor in donors for v in (donor, donor & wires[32])]
    physical = {(POS & t & ~v) | (NEG & v & ~t) for t in targets for v in outputs}
    minimal = inclusion_minimal(physical)
    source = (root.parent / 'lean/PEqualNP/Research/PlaneCase35ZeroFortyThreeRowSensitivity.lean').read_text()
    literals = source.split('let raw : List Nat := [', 1)[1].split(']', 1)[0]
    assert tuple(int(x.strip(), 16) for x in literals.split(',')) == minimal
    print('targets / donors / comparisons / distinct / minimal', len(targets), len(donors),
          len(targets)*len(outputs), len(physical), len(minimal))
    packings = [[minimal[int(i.strip())] for i in section.split(']', 1)[0].split(',')]
                for section in source.split('let indices : List Nat := [')[1:]]
    assert len(packings) == 2
    joint_support(minimal)
    suites = census(minimal, packings[0], 0)
    census(minimal, packings[1], 1 << 9)
    forced = sum(m for m in minimal if m.bit_count() == 1)
    assert reduce(and_, suites) == forced | (1 << 9)
    print('single-row deletion: infeasible / rises to 38 / stays 35',
          forced.bit_count(), 1, 520 - forced.bit_count() - 1)


if __name__ == '__main__':
    main()
