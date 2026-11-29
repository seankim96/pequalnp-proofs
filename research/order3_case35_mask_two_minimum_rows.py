"""Link the (2,19,2) frontier's signed wire comparisons to the Lean row-cover theorem."""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path

from order3_case35_two_row_obstructions import NEG, POS, frontier, minimum_row_set, prefix_sources


def main():
    research = Path(__file__).resolve().parent
    path = research / 'results/case35-h19-2-19-mask2-postmask-frontier-81.json.gz'
    left, right = frontier(path, '81cfb759269a6cb7ee55fdc17b1196cd938ce6f7f22d23634e9f75c86d43a832')
    wires = prefix_sources()
    guard = wires[32]
    wires.append(wires[2] | (wires[19] & guard))
    targets = left | right
    clauses = {
        (POS & target & ~output) | (NEG & output & ~target)
        for target in targets for donor in wires for output in (donor, donor & guard)
    }
    minimal = []
    for clause in sorted(clauses, key=lambda m: (m.bit_count(), m)):
        if not any(subset & clause == subset for subset in minimal):
            minimal.append(clause)
    # Re-read the theorem's first binding, preserving order and rejecting extra tokens.
    module = research.parent / 'lean/PEqualNP/Research/PlaneCase35MaskTwoMinimumRows.lean'
    literal = module.read_text().split('let clauses : List Nat := [', 1)[1].split(']', 1)[0]
    formal = [int(token.strip(), 16) for token in literal.split(',')]
    assert minimal == formal and all(any(s & c == s for s in formal) for c in clauses)
    print('targets, wires, signed comparisons, unique masks, minimal masks',
          len(targets), len(wires), 2 * len(targets) * len(wires), len(clauses), len(formal))
    for name, allowed in [('all', POS | NEG), ('positive', POS)]:
        chosen, _ = minimum_row_set({m & allowed for m in formal})
        selection = sum(1 << j for j in chosen)
        assert all(m & selection for m in clauses)
        print(name, len(chosen), chosen)

    positive_packing = []
    used = 0
    for m in formal:
        if not m & NEG and not m & used:
            positive_packing.append(m)
            used |= m
    print('disjoint all-positive requirements', len(positive_packing))
    assert len(positive_packing) == 25

    @lru_cache(None)
    def positive_cost(residual):
        return len(minimum_row_set(set(residual))[0])

    # Prescribe exactly one particular negative and let the positives vary freely.
    sizes = Counter()
    optimal_negatives = []
    for j in range(52, 520):
        cost = 1 + positive_cost(tuple(m & POS for m in formal if not m >> j & 1))
        sizes[cost] += 1
        if cost == 26:
            optimal_negatives.append(j - 52)
    print('size / number of prescribed negatives', sorted(sizes.items()))
    print('negative-family indices attaining 26', optimal_negatives)

    # At equality, one row is forced in each of the 25 disjoint positive masks.
    choices = [[r for r in range(52) if m >> r & 1] for m in positive_packing]
    patterns = Counter()
    negatives = Counter()
    for positive_rows in product(*choices):
        selected = sum(1 << r for r in positive_rows)
        allowed = NEG
        for m in formal:
            if not selected & m:
                allowed &= m
        if allowed:
            patterns[positive_rows] = allowed.bit_count()
            negatives.update(j for j in range(468) if allowed >> (52 + j) & 1)
    assert sorted(negatives) == optimal_negatives
    print('size-26 suites / positive parts / negative choices',
          patterns.total(), len(patterns), len(negatives))
    print('multiplicity per eligible negative', sorted(Counter(negatives.values()).items()))


if __name__ == '__main__':
    main()
