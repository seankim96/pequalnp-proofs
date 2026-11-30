"""Replay the independent and dependent guarded wire-33 row requirements."""
from collections import Counter
from itertools import combinations
from pathlib import Path

from order3_case35_mask_three_profile_minimum import inclusion_minimal
from order3_case35_two_row_obstructions import (
    NEG, POS, frontier, minimum_row_set, prefix_sources,
)


def minimum_suites(masks):
    fixed = sum(m for m in masks if m.bit_count() == 1)
    assert fixed.bit_count() == 21
    residual = [m for m in masks if not m & fixed]
    available = [r for r in range(520) if not fixed >> r & 1]
    pairs = {(a, b) for a, b in combinations(available, 2)
             if all(m & ((1 << a) | (1 << b)) for m in residual)}
    return fixed, pairs


def main():
    root = Path(__file__).resolve().parent
    archive = root / 'results/case35-h19-19-33-mask1-postmask-frontier-105.json.gz'
    independent, dependent = frontier(
        archive, 'cb22f6399cc50c60a87a91a8f42adabe6f8b1d56cfc32cc9cc2e48ada2a6fb45')
    wires = prefix_sources()
    guard = wires[32]
    donors = [*wires, wires[33] | (wires[19] & guard)]
    outputs = [output for wire in donors for output in (wire, wire & guard)]
    by_target = {t: {(POS & t & ~out) | (NEG & out & ~t) for out in outputs}
                 for t in independent | dependent}
    families = {}
    for label, targets in [('independent', independent), ('dependent', dependent),
                           ('combined', independent | dependent)]:
        masks = set.union(*(by_target[t] for t in targets))
        minimal = inclusion_minimal(masks)
        families[label] = minimal
        rows, _ = minimum_row_set(set(minimal))
        selected = sum(1 << r for r in rows)
        assert all(m & selected for m in masks)
        print(label, 'targets / comparisons / distinct / minimal / minimum',
              len(targets), len(targets) * len(outputs), len(masks), len(minimal), len(rows), rows)

    all_masks = families['combined']
    module = root.parent / 'lean/PEqualNP/Research/PlaneCase35WireThirtyThreeProfileMinimum.lean'
    literal = module.read_text().split('let raw : List Nat := [', 1)[1].split(']', 1)[0]
    assert tuple(int(n.strip(), 16) for n in literal.split(',')) == all_masks
    fixed, pairs = minimum_suites(families['independent'])
    combined_fixed, remaining = minimum_suites(all_masks)
    assert fixed == combined_fixed
    filtered = {(a, b) for a, b in pairs
                if all(m & (fixed | (1 << a) | (1 << b)) for m in families['dependent'])}
    assert filtered == remaining
    print('optimal pairs before / after dependent target', len(pairs), len(remaining))
    print('optimal pairs by number of negative rows',
          [sum((a >= 52) + (b >= 52) == k for a, b in remaining) for k in range(3)])
    # After the singletons are fixed, one pure-positive and one pure-negative
    # clause force any two-row completion to spend one row on each side.
    residual = [m for m in all_masks if not m & fixed]
    pure_positive = next(m for m in residual if not m & NEG)
    assert any(not m & POS for m in residual)
    profiles = {}
    for pos in range(52):
        if not pure_positive >> pos & 1:
            continue
        possible = NEG
        for mask in residual:
            if not mask >> pos & 1:
                possible &= mask
        profiles[pos] = possible
    direct = {(pos, neg) for pos, possible in profiles.items()
              for neg in range(52, 520) if possible >> neg & 1}
    assert direct == remaining
    # A pure negative mask forces one of the two extra rows to be negative.
    assert any(not m & POS for m in residual)
    for pos, possible in profiles.items():
        if not possible:
            missed = [i for i, mask in enumerate(all_masks) if not mask & (fixed | (1 << pos))]
            i, j = next((i, j) for i, j in combinations(missed, 2)
                        if not all_masks[i] & all_masks[j] & NEG)
            print('excluded extra positive row / obstructing minimal-mask indices', pos, i, j)
    print('independent completions per positive row', sorted(Counter(a for a, b in pairs).items()))
    print('combined completions per candidate positive row',
          [(p, mask.bit_count()) for p, mask in profiles.items()])
    print('admissible negative rows for positive row 44, as a 520-bit mask', hex(profiles[44]))
    # A lost minimal mask has no retained clause contained in it.
    # Its complement then meets every retained clause but misses that mask.
    targets = sorted(by_target)
    providers = {sum(1 << i for i, target in enumerate(targets) if m in by_target[target])
                 for m in all_masks}
    essential = {m.bit_length() - 1 for m in providers if m.bit_count() == 1}
    optional = sorted(set(range(len(targets))) - essential)
    for n in range(len(optional) + 1):
        cores = []
        for extra in combinations(optional, n):
            core = essential.union(extra)
            retained = set.union(*(by_target[targets[i]] for i in core)) if core else set()
            if set(all_masks) <= retained:
                cores.append(sorted(core))
        if cores:
            assert len(cores[0]) == len(minimum_row_set(providers)[0])
            print('minimum targets preserving every suite / number of cores', len(cores[0]), len(cores))
            print('dependent target index / number of minimum cores retaining it',
                  targets.index(next(iter(dependent))),
                  sum(any(targets[i] in dependent for i in core) for core in cores))
            print('minimum target cores (zero-based, sorted by unsigned mask)', cores)
            break
    # The mandatory rows meet none of these two disjoint masks.
    a, b = next((a, b) for a, b in combinations(residual, 2) if not a & b)
    print('mandatory singletons / additional disjoint masks', fixed.bit_count(), hex(a), hex(b))


if __name__ == '__main__':
    main()
