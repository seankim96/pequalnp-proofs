"""Reconstruct the 24 guarded-wire-38 targets and certify the unique minimum row suite."""
from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import and_
from pathlib import Path

from order3_case35_mask_three_profile_minimum import inclusion_minimal
from order3_case35_two_row_obstructions import NEG, POS, frontier, prefix_sources


def alternative(family, optimum):
    """Find a cover of size at most 16 omitting one of the optimum rows."""
    def choose(masks, k):
        if not masks:
            return 0
        if not masks[0] or k == 0:
            return None
        if k == 1:
            common = reduce(and_, masks)
            return common & -common if common else None
        used = 0
        count = 0
        for m in masks:
            if not (m & used):
                used |= m
                count += 1
                if count > k:
                    return None
        options = masks[0]
        while options:
            bit = options & -options
            options ^= bit
            rest = choose([m for m in masks if not m & bit], k - 1)
            if rest is not None:
                return rest | bit
        return None

    for r in range(520):
        if optimum >> r & 1:
            masks = inclusion_minimal(m & ~(1 << r) for m in family)
            found = choose(masks, optimum.bit_count())
            if found is not None:
                assert found != optimum and found.bit_count() <= optimum.bit_count()
                assert all(m & found for m in family)
                return found
    return None


def main():
    root = Path(__file__).resolve().parent
    independent, dependent = frontier(
        root / 'results/case35-h19-19-38-mask1-postmask-frontier-107.json.gz',
        '57c13c6e51fec92fff9705650d87f104448aba3dbe78da20b4e22e22a10243d5')
    targets = sorted(independent | dependent)
    wires = prefix_sources()
    guard = wires[32]
    donors = [*wires, wires[38] | (wires[19] & guard)]
    outputs = [out for wire in donors for out in (wire, wire & guard)]
    table = [[(POS & t & ~out) | (NEG & out & ~t) for out in outputs] for t in targets]
    masks = set().union(*table)
    minimal = inclusion_minimal(masks)
    module = root.parent / 'lean/PEqualNP/Research/PlaneCase35WireThirtyEightUniqueSuite.lean'
    raw = module.read_text().split('let raw : List Nat := [')[1].split(']')[0]
    assert tuple(int(x.strip(), 16) for x in raw.split(',')) == minimal
    fixed = sum(m for m in minimal if m.bit_count() == 1)
    residual = [m for m in minimal if not m & fixed]
    assert len(residual) + fixed.bit_count() == len(minimal)
    common = reduce(and_, residual)
    assert common == 1 << 48 and fixed.bit_count() == 15 and not fixed & common
    assert all(m & (fixed | common) for m in masks)
    print('targets / physical comparisons / distinct masks / minimal masks',
          len(targets), len(targets) * len(outputs), len(masks), len(minimal))
    print('forced rows', [r for r in range(520) if fixed >> r & 1], 'unique extension', 48)
    # A certificate among minimal masks must retain every singleton, or deleting
    # that singleton row from the optimum leaves a smaller feasible suite.
    assert all(a != common for a in residual)
    assert all(a & b != common for a, b in combinations(residual, 2))
    triples = [t for t in combinations(residual, 3) if reduce(and_, t) == common]
    assert triples
    print('minimum comparisons forcing the unique optimum / minimal-mask certificates',
          fixed.bit_count() + 3, len(triples))
    print('first triple: zero-based minimal-mask indices', [minimal.index(m) for m in triples[0]])
    for m in triples[0]:
        print('target index / donor index / guarded flag',
              [(i, j//2, j%2) for i, row in enumerate(table) for j, v in enumerate(row) if v == m])
    # Avoiding row 48 forces at least two additional rows. Enumerate all pairs.
    available = [r for r in range(520) if not (fixed | common) >> r & 1]
    pairs = [(a, b) for a, b in combinations(available, 2)
             if all(m & ((1 << a) | (1 << b)) for m in residual)]
    assert pairs
    print('minimum rows avoiding 48 / suites / by negative-row count',
          fixed.bit_count() + 2, len(pairs), sorted(Counter((a >= 52)+(b >= 52) for a, b in pairs).items()))
    # Every retained target generates some of the minimal masks. Their providers
    # form a hitting-set instance on the 24 target indices. Missing a minimal
    # mask changes the feasible suites, as witnessed by that mask's complement.
    providers = {frozenset(i for i, row in enumerate(table) if m in row) for m in minimal}
    essential = set().union(*(p for p in providers if len(p) == 1))
    rest = sorted(set(range(len(targets))) - essential)
    for n in range(len(rest) + 1):
        cores = [essential | set(s) for s in combinations(rest, n)
                 if all(p & (essential | set(s)) for p in providers)]
        if cores:
            print('minimum targets preserving every suite / number of cores', len(cores[0]), len(cores))
            print('first target core: unsigned-mask order', sorted(cores[0]))
            break

    # Each alternate suite fails on a disjoint set of targets. A family
    # preserving the unique optimum must contain a target from each set.
    swaps = [
        0x1cc1bd0202081,
        0x1cc1bd0202041,
        0x1cc1bd02000c1,
        0x1cc1bd00020c1,
        0x1cc1ad02020c1,
        0x1cc19d02020c1,
        0x1cc13d02020c1,
        0x1cc0bd02020c1,
        0x1c81bd02020c1,
        0x1c41bd02020c1,
        0x16c1bd02020c0,
        0x1cc1b902020c1,
        0x18c1bd02020c1,
        0x1cc1b502020c1,
        0x1cc1bc02020c1
    ]
    optimum = fixed | common
    cuts = []
    for swap in swaps:
        assert swap.bit_count() == 16 and (swap ^ optimum).bit_count() == 2
        failed = {i for i, row in enumerate(table) if any(not swap & m for m in row)}
        assert failed and all(failed.isdisjoint(old) for old in cuts)
        cuts.append(failed)
    assert len(cuts) == 15
    families = [set(chosen) for chosen in product(*(sorted(cut) for cut in cuts))]
    unique = []
    for chosen in families:
        members = inclusion_minimal(m for i in chosen for m in table[i])
        if alternative(members, optimum) is None:
            unique.append(sorted(chosen))
    assert unique
    print('minimum targets preserving the unique optimum / candidate families / valid families',
          len(cuts), len(families), len(unique))
    print('disjoint target requirements', [sorted(c) for c in cuts])


if __name__ == '__main__':
    main()
