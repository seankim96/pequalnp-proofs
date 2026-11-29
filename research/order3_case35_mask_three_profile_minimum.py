"""Replay case-35 (3,19,2) raw mismatch masks and count all minimum test suites."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path

from order3_case35_two_row_obstructions import NEG, POS, frontier, minimum_row_set, prefix_sources


def inclusion_minimal(masks):
    result = []
    for mask in sorted(set(masks), key=lambda m: (m.bit_count(), m)):
        if not any(other & mask == other for other in result):
            result.append(mask)
    return tuple(result)


def negative_count(masks, size):
    """Count subsets by inclusion-exclusion, combining equal unions of missed masks."""
    weights = {0: 1}
    for mask in masks:
        expanded = Counter(weights)
        for union, weight in weights.items():
            expanded[union | mask] -= weight
        weights = {union: weight for union, weight in expanded.items() if weight}
    return sum(weight * comb(468 - union.bit_count(), size) for union, weight in weights.items())


def profile_count(masks, size):
    """Independent check by choosing how many distinct rows to take from each type."""
    profiles = Counter(sum(1 << i for i, m in enumerate(masks) if m >> r & 1)
                       for r in range(468))
    counts = {(0, 0): 1}
    for profile, count in profiles.items():
        expanded = Counter(counts)
        for (n, covered), ways in counts.items():
            for extra in range(1, min(size - n, count) + 1):
                expanded[n + extra, covered | profile] += ways * comb(count, extra)
        counts = expanded
    return counts[size, (1 << len(masks)) - 1]


def main():
    research = Path(__file__).resolve().parent
    path = research / 'results/case35-h19-3-19-mask2-postmask-frontier-82.json.gz'
    left, right = frontier(path, '1cf59ff137d029a15d9add186aaabc54c99fc442936d9a9725b4ed5b8b3a7892')
    sources = prefix_sources()
    guard = sources[32]
    wires = [*sources, sources[3] | (sources[19] & guard)]
    targets = left | right
    clauses = {(POS & target & ~output) | (NEG & output & ~target)
               for target in targets for donor in wires for output in (donor, donor & guard)}
    masks = inclusion_minimal(clauses)
    module = research.parent / 'lean/PEqualNP/Research/PlaneCase35MaskThreeProfileMinimum.lean'
    raw = module.read_text().split('let raw : List Nat := [', 1)[1].split(']', 1)[0]
    assert masks == tuple(int(token.strip(), 16) for token in raw.split(','))
    selected, _ = minimum_row_set(clauses)
    selection = sum(1 << i for i in selected)
    assert all(m & selection for m in clauses)
    print('targets / wires / comparisons / distinct / minimal',
          len(targets), len(wires), len(targets) * len(wires) * 2, len(clauses), len(masks))
    print('minimum and selected row indices', len(selected), selected)

    forced = sum(m for m in masks if m.bit_count() == 1)
    assert not forced & NEG
    residual = [m for m in masks if not m & forced]
    positive_clauses = {m for m in masks if not m & NEG}
    negative_clauses = {m for m in masks if not m & POS}
    min_pos = len(minimum_row_set(positive_clauses)[0])
    min_neg = len(minimum_row_set(negative_clauses)[0])
    print('forced positives / minimum for pure positive and pure negative clauses',
          forced.bit_count(), min_pos, min_neg)
    remaining = [r for r in range(52) if not forced >> r & 1]
    for npos in range(min_pos, len(selected) - min_neg + 1):
        nneg = len(selected) - npos
        signatures = Counter()
        for chosen in combinations(remaining, npos - forced.bit_count()):
            bits = sum(1 << r for r in chosen)
            missing = [m for m in residual if not m & bits]
            if all(m & NEG for m in missing):
                signatures[inclusion_minimal(m >> 52 for m in missing)] += 1
        total, extendible = 0, 0
        for signature, multiplicity in signatures.items():
            count = negative_count(signature, nneg)
            assert count == profile_count(signature, nneg)
            total += count * multiplicity
            if count:
                extendible += multiplicity
        print('positives / negatives / extendible positive sets / suites',
              npos, nneg, extendible, total)


if __name__ == '__main__':
    main()
