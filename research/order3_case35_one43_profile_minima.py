"""Replay the OR(1,43) conditional comparison families and count minimum suites."""
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, product
import gzip
import json
import re
from math import comb
from pathlib import Path

from order3_case35_h19_and_or_and import check_record, repeated_weight
from order3_case35_h19_operand_traces import min_or_weight
from order3_case35_mask_three_profile_minimum import inclusion_minimal
from order3_case35_masked_certificate_cover import minimum_cover
from order3_case35_two_row_obstructions import NEG, POS, frontier, prefix_sources


def suite_histogram(masks, budget):
    """Count unordered suites of the given size, binned by number of negative rows."""
    forced = sum(m for m in masks if m.bit_count() == 1)
    if budget < forced.bit_count():
        return ()
    residual = tuple(m for m in masks if not m & forced)

    @lru_cache(None)
    def visit(remaining, slots):
        if not remaining:
            # A smaller cover would disprove the claimed minimum.
            assert slots == 0
            return (1,)
        if not slots or not remaining[0]:
            return ()
        occupied = packed = 0
        for mask in remaining:
            if not occupied & mask:
                occupied |= mask
                packed += 1
                if packed > slots:
                    return ()
        # Partition solutions by their first selected row in the smallest mask.
        pivot = remaining[0]
        excluded = 0
        counts = Counter()
        while pivot:
            row = pivot & -pivot
            pivot -= row
            tail = {m & ~excluded for m in remaining if not m & row}
            clauses = tuple(sorted(tail, key=lambda m: (m.bit_count(), m)))
            for negatives, count in enumerate(visit(clauses, slots - 1)):
                counts[negatives + int(bool(row & NEG))] += count
            excluded |= row
        return tuple(counts[i] for i in range(max(counts, default=-1) + 1))

    return (0,) * (forced & NEG).bit_count() + visit(residual, budget - forced.bit_count())


def pivot_optima(source, masks, floor):
    """At equality, one row must be chosen from every block of the Lean packing."""
    # The first two lists in this proof belong to the combined family.
    # The next two belong to the dependent-only family.
    indices = re.findall(r'let indices : List Nat := (\[[0-9, ]+\])', source)
    assert len(indices) == 4
    choices = indices[:2] if floor == 41 else indices[2:]
    optima = set()
    for pivot, raw in zip((4, 9), choices):
        blocks = [masks[i] for i in json.loads(raw)]
        assert len(blocks) == floor - 1
        assert all(not (m >> pivot & 1) for m in blocks)
        assert all(not (a & b) for a, b in combinations(blocks, 2))
        forced = (1 << pivot) | sum(m for m in blocks if m.bit_count() == 1)
        options = [[1 << r for r in range(520) if m >> r & 1]
                   for m in blocks if m.bit_count() > 1]
        for bits in product(*options):
            suite = forced | sum(bits)
            if all(suite & mask for mask in masks):
                optima.add(suite)
    assert all(m.bit_count() == floor for m in optima)
    fixed = reduce(int.__and__, optima)
    used = reduce(int.__or__, optima)
    hist = Counter((m & NEG).bit_count() for m in optima)
    print('rows in every minimum suite', [r for r in range(520) if fixed >> r & 1])
    print('rows used in some minimum suite', used.bit_count())
    singles = sum(m for m in masks if m.bit_count() == 1)
    sensitive = [r for r in range(520) if (fixed & ~singles) >> r & 1]
    for n in range(1, len(sensitive) + 1):
        for removed in combinations(sensitive, n):
            excluded = sum(1 << r for r in removed)
            reduced = inclusion_minimal(m & ~excluded for m in masks)
            print('deleted nonsingleton backbone rows / minimum and count',
                  removed, first_minimum(reduced, floor + 1))
    return tuple(hist[i] for i in range(max(hist) + 1))


def first_minimum(masks, lower):
    if 0 in masks:
        return None, 0
    for budget in range(lower, 521):
        count = sum(suite_histogram(masks, budget))
        if count:
            return budget, count
    raise ValueError("nonempty finite requirements must be jointly hittable")


def pivot_profiles(masks, floor):
    """Find the first feasible total size for each exact restriction to rows 4 and 9."""
    result = []
    for chosen in ((), (9,), (4,), (4, 9)):
        forbidden = sum(1 << r for r in (4, 9) if r not in chosen)
        restricted = inclusion_minimal([m & ~forbidden for m in masks] + [1 << r for r in chosen])
        result.append((chosen, *first_minimum(restricted, floor)))
    return result


def packing_robustness(root):
    """Vary the pack rows only, preserving the operand and guard side witnesses."""
    file = root / 'results/case35-h19-1-43-mask0-weighted-110.jsonl.gz'
    a, p, cert, extra, original_floor = json.loads(gzip.decompress(file.read_bytes()))
    tests = sorted(cert['packs'], key=lambda t: (len(t[1]), t[0]))
    assert len(tests) == 128 and extra[-1] == 4 and original_floor == 20
    weights = [len(flags) for _, flags in tests]
    # Shifting every weight by the smallest keeps the generating function small.
    base = weights[0]
    ways = [Counter() for _ in range(98)]
    ways[0][0] = 1
    for i, weight in enumerate(weights):
        for k in range(min(i + 1, 97), 0, -1):
            for total, count in ways[k - 1].items():
                ways[k][total + weight - base] += count
    assert sum(ways[97].values()) == comb(128, 97)

    def threshold(k):
        trace = min(2 * min_or_weight(k, 2), 2 * repeated_weight(k))
        return 20 * k + 1 - trace

    def replay(selected):
        return check_record((int(a, 16), int(p, 16), dict(cert, packs=selected), extra))[2]

    needed = threshold(97)
    passing = sum(count for t, count in ways[97].items() if 97 * base + t >= needed)
    assert replay(tests[-97:]) == 20
    guaranteed = [k for k in range(97, 129) if sum(weights[:k]) >= threshold(k)]
    first = min(guaranteed)
    assert guaranteed == list(range(first, 129))
    assert replay(tests[:first]) >= 20
    assert sum(weights[:first - 1]) < threshold(first - 1)
    print('97 retained packing rows: width threshold / least / greatest / passing subsets / all',
          needed, sum(weights[:97]), sum(weights[-97:]), passing, comb(128, 97))
    print('worst-case retained threshold / arbitrary packing rows removable',
          first, 128 - first)
    for k in (first - 1, first):
        print('retained / worst width / width needed for floor 20', k, sum(weights[:k]), threshold(k))


def main():
    root = Path(__file__).resolve().parent
    file = root / 'results/case35-h19-1-43-mask0-postmask-frontier-109.json.gz'
    independent, dependent = frontier(
        file, '3ebf2215170af4ca1ccfde1649a436a3fddfafaf7e482ad7d1e8328f715276c6')
    wires = prefix_sources()
    sources = [*wires, wires[1] | wires[43]]
    outputs = [out for donor in sources for out in (donor, donor & wires[32])]
    targets = independent | dependent
    by_target = {t: {(POS & t & ~out) | (NEG & out & ~t) for out in outputs} for t in targets}

    lean = root.parent / 'lean/PEqualNP/Research/PlaneCase35OneFortyThreeProfileMinima.lean'
    source = lean.read_text()
    families = {}
    for name, group, floor in [('independent', independent, 41), ('dependent', dependent, 4),
                               ('combined', targets, 41)]:
        masks = set.union(*(by_target[t] for t in group))
        minimal = inclusion_minimal(masks)
        families[name] = minimal
        if name != 'independent':
            text = source.split('let ' + name + ' : List Nat := [', 1)[1].split(']', 1)[0]
            assert tuple(int(s.strip(), 16) for s in text.split(',')) == minimal
        hist = suite_histogram(minimal, floor)
        assert sum(hist) > 0
        print(name, 'targets / comparisons / distinct / minimal / minimum',
              len(group), len(group) * len(outputs), len(masks), len(minimal), floor)
        print('minimum suites / counts by negative rows', sum(hist), hist)
        if name != 'independent':
            assert pivot_optima(source, minimal, floor) == hist
        profiles = pivot_profiles(minimal, floor)
        assert sum(count for _, k, count in profiles if k == floor) == sum(hist)
        print('selected pivot rows / minimum / minimum suites', profiles)

    # The complement of any missing minimal mask hits all larger/incomparable
    # retained masks. Hence every minimal mask needs at least one provider.
    extras = sorted(dependent - independent)
    new_masks = set(families['combined']) - set(families['independent'])
    clauses = [frozenset(i for i, t in enumerate(extras) if mask in by_target[t])
               for mask in new_masks]
    chosen = minimum_cover(clauses)
    base = set.union(*(by_target[t] for t in independent))
    retained = base.union(*(by_target[extras[i]] for i in chosen))
    assert inclusion_minimal(retained) == families['combined']
    print('new minimal requirements / extra dependent targets / minimum needed',
          len(new_masks), len(extras), len(chosen))
    print('one minimum set of additional target columns', [hex(extras[i]) for i in chosen])

    packing_robustness(root)


if __name__ == '__main__':
    main()
