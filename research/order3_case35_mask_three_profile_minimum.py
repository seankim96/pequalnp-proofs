"""Replay case-35 guarded wire-19 mismatch masks and count all minimum test suites."""
import argparse
import json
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


FRONTIERS = {
    3: (82, '1cf59ff137d029a15d9add186aaabc54c99fc442936d9a9725b4ed5b8b3a7892', 'Three'),
    4: (83, 'c9151dc45a470b299727e29a518e365d44ddfb238333b21b371939807fbf5435', 'Four'),
    5: (84, '8a1c1ff7ab8acdf70358cb3a5a727a95c0a0dd19799dfd470ac232c0df84abda', 'Five'),
    6: (85, '4977a51143d06df5453762caba28a76afb5fc92eab0dd2141dac60fc546cdd96', 'Six'),
    8: (86, 'ac4a90dda24f745735765e7e1d8a1b0927bc278a957918d2858e8ee4a5026383', 'Eight'),
    9: (87, '015d12d35c18e9c56f34fe567fdc2e1a1c4d00614fc94598d4333fa3217735c3', 'Nine'),
    10: (88, '4a74945cac2ff58b33d897dc96aebaca25689bf75ab8d6993d30ce0b173f2e7d', 'Ten'),
    11: (89, '50a92158c454d5552e4c91595ac293a26d3c7d29958364816194f0d9ac914e98', 'Eleven'),
    13: (90, 'ac3ec96bb744700cae983a20fc2c90cb910a740562c6ac6035a8a02a1481b1d3', 'Thirteen'),
    14: (91, '5556b60d0fabc6430b8e647afdc6d1c4c98e4ef3c64ef490807ab3df484a517e', 'Fourteen'),
    15: (92, '4f6c0db5495d383db834e17b926a03592e66488983e2f5c6c9b4e04be61e179c', 'Fifteen'),
    16: (93, 'b43a179b157d25ab90d02a11c7603018142e9c01271d58efff03ed94425d380d', 'Sixteen'),
    18: (94, '447c9cf2509e6f6cda7b1bf246bdd52dcb7c24c5afc0a72b8ad349082abf535c', 'Eighteen'),
    20: (95, '0175df02edbec119fdf54c61e5b76f6b3d56a42e59a2a284e7d48c9454f07945', 'Twenty'),
    21: (96, 'd10e3e15d8b54f2eca67346a86653a663c813a41a267db15ffee2f664f2bf910', 'TwentyOne'),
    22: (97, '3ed7d92b29efed6bff727d26851a0bd20d8997ce16455d6a1f57a97f486096e4', 'TwentyTwo'),
    23: (98, '778f007f3c6174262be4c7bd4859204f77f040c5345f82030c21f9b4b3e98ca0', 'TwentyThree'),
    24: (99, '98bb346cca730f2f168168d799e7484c7866a55214821ede2b960fb8ae91897a', 'TwentyFour'),
    25: (100, 'a957f5d7994228b0370f5b867bb17b223ffaa38e53ae6eba15f0dca99288ddd7', 'TwentyFive'),
    26: (101, '68a3716b627b0eae7713b966d5d741549ce4e9336e3fd920039f29bca17475e1', 'TwentySix'),
    27: (102, '6ffa5c387fb13c5cc196c570c486e40a8492e429d26bfd6659506d2ba6426e58', 'TwentySeven'),
    30: (103, '8bf1cb9e3c22ed27036d10466348c17338f7e8fd96541e6a3d3806436afb7f93', 'Thirty'),
}


def frontier_path(directory, wire, checkpoint):
    pair = f'{wire}-19-mask2' if wire < 19 else f'19-{wire}-mask1'
    return directory / f'case35-h19-{pair}-postmask-frontier-{checkpoint}.json.gz'


def verify_physical_dual(path, targets, wires, guard, selected):
    """A witness is (ascending target index, donor index, guard flag, weight)."""
    data = json.loads(path.read_text())
    ordered = sorted(targets)
    loads = [0] * 520
    total = 0
    for target, donor, masked, weight in data:
        assert 0 <= target < len(ordered) and 0 <= donor < len(wires)
        assert masked in (0, 1) and isinstance(weight, int) and weight > 0
        output = wires[donor] & guard if masked else wires[donor]
        mismatch = (POS & ordered[target] & ~output) | (NEG & output & ~ordered[target])
        assert mismatch & selected
        for row in range(len(loads)):
            if mismatch >> row & 1:
                loads[row] += weight
        total += weight
    capacity = max(loads)
    assert capacity > 0 and (total + capacity - 1) // capacity == selected.bit_count()
    print('physical dual comparisons / total weight / maximum row load', len(data), total, capacity)


def verify_critical(path, targets, wires, guard, optimum):
    records = json.loads(path.read_text())
    ordered = sorted(targets)
    masks = []
    for record in records:
        t, d, flag = record['comparison']
        assert 0 <= t < len(ordered) and 0 <= d < len(wires) and flag in (0, 1)
        out = wires[d] & guard if flag else wires[d]
        masks.append((POS & ordered[t] & ~out) | (NEG & out & ~ordered[t]))
    assert len(set(masks)) == len(masks)
    assert len(minimum_row_set(set(masks))[0]) == optimum
    for i, record in enumerate(records):
        rows = set(record['without'])
        assert len(rows) == optimum - 1 and all(0 <= r < 520 for r in rows)
        bits = sum(1 << r for r in rows)
        assert [j for j, m in enumerate(masks) if not bits & m] == [i]
    print('deletion-critical physical comparisons / minimum', len(masks), optimum)
    return len(masks)


def verify_core_minimum(path, masks, row_minimum, example_size):
    """Every equally hard subfamily must hit each witnessed set of missed comparisons."""
    blockers = set()
    for rows in json.loads(path.read_text()):
        assert len(set(rows)) < row_minimum and all(0 <= row < 520 for row in rows)
        bits = sum(1 << row for row in set(rows))
        missed = sum(1 << i for i, mask in enumerate(masks) if not mask & bits)
        assert missed
        blockers.add(missed)
    lower = len(minimum_row_set(blockers)[0])
    assert lower == example_size
    print('distinct blockers / minimum comparisons preserving row minimum', len(blockers), lower)

    forced = {b.bit_length() - 1 for b in blockers if b.bit_count() == 1}
    forced_bits = sum(1 << i for i in forced)
    residual = [b for b in blockers if not b & forced_bits]
    # Branch on a missed blocker. Excluding earlier choices partitions the
    # completions by the first chosen member of that blocker.
    def visit(pending, chosen, available):
        if not pending:
            assert chosen.bit_count() == lower
            family = {m for i, m in enumerate(masks) if chosen >> i & 1}
            return 1, int(len(minimum_row_set(family)[0]) == row_minimum)
        if chosen.bit_count() >= lower:
            return 0, 0
        choices = min((b & available for b in pending), key=int.bit_count)
        candidates = valid = 0
        while choices:
            bit = choices & -choices
            choices ^= bit
            available ^= bit
            count, successes = visit([b for b in pending if not b & bit],
                                     chosen | bit, available)
            candidates += count
            valid += successes
        return candidates, valid

    candidates, valid = visit(residual, forced_bits, ((1 << len(masks)) - 1) ^ forced_bits)
    print('mandatory mask indices / candidates after blockers / optimum minimal-mask families',
          len(forced), candidates, valid)
    assert valid


def verify_fractional(path, clauses, masks):
    data = json.loads(path.read_text())
    scale = data['scale']
    assert isinstance(scale, int) and scale > 0
    rows, dual = data['rows'], data['masks']
    for pairs, size in ((rows, 520), (dual, len(masks))):
        assert len(dict(pairs)) == len(pairs)
        assert all(isinstance(i, int) and 0 <= i < size and isinstance(w, int) and w > 0
                   for i, w in pairs)
    assert all(sum(w for i, w in rows if mask >> i & 1) >= scale for mask in clauses)
    assert all(sum(w for i, w in dual if masks[i] >> row & 1) <= scale for row in range(520))
    total = sum(w for _, w in rows)
    assert total == sum(w for _, w in dual)
    print('fractional cover numerator / denominator', total, scale)


def main(wire=3, dual=None, critical=None, core_bound=None, fractional=None):
    research = Path(__file__).resolve().parent
    checkpoint, digest, name = FRONTIERS[wire]
    path = frontier_path(research / 'results', wire, checkpoint)
    left, right = frontier(path, digest)
    sources = prefix_sources()
    guard = sources[32]
    wires = [*sources, sources[wire] | (sources[19] & guard)]
    targets = left | right
    clauses = {(POS & target & ~output) | (NEG & output & ~target)
               for target in targets for donor in wires for output in (donor, donor & guard)}
    masks = inclusion_minimal(clauses)
    module = research.parent / f'lean/PEqualNP/Research/PlaneCase35Mask{name}ProfileMinimum.lean'
    raw = module.read_text().split('let raw : List Nat := [', 1)[1].split(']', 1)[0]
    assert masks == tuple(int(token.strip(), 16) for token in raw.split(','))
    selected, _ = minimum_row_set(clauses)
    if critical is not None:
        example_size = verify_critical(critical, targets, wires, guard, len(selected))
        if core_bound is not None:
            verify_core_minimum(core_bound, masks, len(selected), example_size)
    if fractional is not None:
        verify_fractional(fractional, clauses, masks)
    selection = sum(1 << i for i in selected)
    assert all(m & selection for m in clauses)
    if dual is not None:
        verify_physical_dual(dual, targets, wires, guard, selection)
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--wire', type=int, choices=sorted(FRONTIERS), default=3)
    parser.add_argument('--dual', type=Path, help='verify a weighted physical comparison certificate')
    parser.add_argument('--critical', type=Path, help='replay a deletion-critical physical comparison family')
    parser.add_argument('--core-bound', type=Path, help='verify minimum size of an equally hard comparison family')
    parser.add_argument('--fractional', type=Path, help='verify matching rational cover and packing weights')
    args = parser.parse_args()
    if args.core_bound and not args.critical:
        parser.error('--core-bound requires --critical')
    main(args.wire, args.dual, args.critical, args.core_bound, args.fractional)
