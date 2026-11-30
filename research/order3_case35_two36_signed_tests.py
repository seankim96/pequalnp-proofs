"""Reconstruct OR(2,36) row requirements and classify all optimal signed test suites."""
from collections import defaultdict
from functools import reduce
from itertools import combinations, product
import json
from pathlib import Path
import re

from order3_case35_one43_profile_minima import suite_histogram
from order3_case35_mask_three_profile_minimum import inclusion_minimal
from order3_case35_two_row_obstructions import NEG, POS, frontier, prefix_sources


def indices(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def transversals(blocks):
    fixed = sum(m for m in blocks if m.bit_count() == 1)
    choices = [[1 << r for r in indices(m)] for m in blocks if m.bit_count() > 1]
    return [fixed | sum(rows) for rows in product(*choices)]


def classify(masks, pos_blocks, neg_blocks):
    packed = pos_blocks + neg_blocks
    assert set(packed) <= set(masks)
    assert all(not a & b for a, b in combinations(packed, 2))
    assert all(not m & NEG for m in pos_blocks) and all(not m & POS for m in neg_blocks)
    positives = [s for s in transversals(pos_blocks) if all(s & m for m in masks if not m & NEG)]
    negatives = [s for s in transversals(neg_blocks) if all(s & m for m in masks if not m & POS)]
    classes = defaultdict(list)
    for pos in positives:
        missed = [m for m in masks if not pos & m]
        completions = frozenset(neg for neg in negatives if all(neg & m for m in missed))
        if completions:
            classes[completions].append(pos)
    common = reduce(int.__and__, (s for group in classes.values() for s in group))
    print('common positive rows', indices(common))
    for pairs, group in classes.items():
        left, right = ({p & block for p in pairs} for block in neg_blocks)
        assert pairs == {a | b for a in left for b in right}
        print('positive alternatives', [indices(s ^ common) for s in group],
              'negative factors', [indices(sum(left)), indices(sum(right))])
    return sum(len(group) * len(pairs) for pairs, group in classes.items())


def optimal_core(independent, extra, joint):
    """Find the fewest added targets that preserve only the 39-row optima."""
    required = inclusion_minimal(independent)
    optional = [inclusion_minimal(raw) for _, raw in extra]
    expected = sum(suite_histogram(joint, 39))
    for n in range(len(extra) + 1):
        cores = []
        for ids in combinations(range(len(extra)), n):
            masks = inclusion_minimal((*required, *(m for i in ids for m in optional[i])))
            # Every joint optimum is included, so equality of counts gives equality of sets.
            if sum(suite_histogram(masks, 39)) == expected:
                cores.append(ids)
        if cores:
            print('minimum-suite equivalence: minimum additional targets / number of cores',
                  n, len(cores))
            return


def dependence_cores(independent_raw, extras, joint):
    """Distinguish the least evidence for two negative rows and for equivalence."""
    # With every positive row available, a single negative can hit every
    # requirement precisely when all purely negative masks share a bit.
    def negative_floor_two(masks):
        negative = [m for m in masks if not m & POS]
        return bool(negative) and not reduce(int.__and__, negative)

    optimal_core(independent_raw, extras, joint)
    clauses = [sum(1 << j for j, (_, raw) in enumerate(extras) if mask in raw)
               for mask in joint if mask not in independent_raw]
    assert all(clauses)
    found = {}
    for n in range(len(extras) + 1):
        full = []
        lower = []
        for selected in combinations(range(len(extras)), n):
            bits = sum(1 << i for i in selected)
            if 'full' not in found and all(bits & clause for clause in clauses):
                full.append(selected)
            if 'lower' not in found and negative_floor_two(independent_raw.union(
                    *(extras[i][1] for i in selected))):
                lower.append(selected)
        for key, result in [('full', full), ('lower', lower)]:
            if result:
                found[key] = result
        if len(found) == 2:
            break
    for key, subsets in found.items():
        print(key, 'least added dependent targets / number of minimum cores / one example',
              len(subsets[0]), len(subsets), [hex(extras[i][0]) for i in subsets[0]])


def main():
    root = Path(__file__).resolve().parent
    a, b = frontier(root / 'results/case35-h19-2-36-mask0-postmask-frontier-110.json.gz',
                    'afe999c4225efb3340aa4d8cdcb1b6fc9afe5f2f19c2facf669d1553f0dfcb59')
    wires = prefix_sources()
    donor = [*wires, wires[2] | wires[36]]
    outputs = [v for w in donor for v in (w, w & wires[32])]
    path = root.parent / 'lean/PEqualNP/Research/PlaneCase35TwoThirtySixSignedTestMinima.lean'
    source = path.read_text()
    lists = [json.loads(s) for s in re.findall(r'let indices : List Nat := (\[[0-9, ]+\])', source)]
    assert len(lists) == 4
    by_target = {t: {(POS & t & ~v) | (NEG & v & ~t) for v in outputs} for t in a | b}
    for label, group, floor in [('combined', a | b, 39), ('dependent', b, 9), ('independent', a, 39)]:
        raw = set.union(*(by_target[t] for t in group))
        masks = inclusion_minimal(raw)
        hist = suite_histogram(masks, floor)
        print(label, 'targets / comparisons / unique / minimal / minimum / counts by negative rows',
              len(group), len(group) * len(outputs), len(raw), len(masks), floor, hist)
        assert sum(hist) > 0
        if label == 'independent':
            continue
        literal = source.split('let ' + label + ' : List Nat := [')[1].split(']')[0]
        assert tuple(int(token.strip(), 16) for token in literal.split(',')) == masks
        offset = 0 if label == 'combined' else 2
        positive, negative = ([masks[i] for i in ids] for ids in lists[offset:offset + 2])
        total = classify(masks, positive, negative)
        assert hist == (0, 0, total)

    dependence_cores(set.union(*(by_target[t] for t in a)),
                     [(t, by_target[t]) for t in sorted(b - a)],
                     inclusion_minimal(set.union(*by_target.values())))


if __name__ == '__main__':
    main()
