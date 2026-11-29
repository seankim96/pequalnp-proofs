"""Compare fixed- and rowwise-swap covers for the 45-wire guarded prefix of case 35."""
from itertools import combinations_with_replacement

from order3_case35_h19_masked_point_pairs import prefix_sources

NEGATIVES = ((1 << 468) - 1) << 52


def maximal(pairs, unordered):
    # Complement the negative rows. Each component is then ordered by subset.
    # A strict improvement increases the total population, even after a swap.
    signed = [(a ^ NEGATIVES, b ^ NEGATIVES) for a, b in pairs]
    tops = []
    for x, y in sorted(signed, key=lambda p: (p[0].bit_count() + p[1].bit_count(), p),
                       reverse=True):
        if any((not (x & ~a or y & ~b)) or (unordered and not (x & ~b or y & ~a))
               for a, b in tops):
            continue
        tops.append((x, y))
    return tops


def main():
    wires = prefix_sources()
    guard = wires[32]
    global_pairs = {}
    layouts = 0
    for i, j in combinations_with_replacement(range(len(wires)), 2):
        for mask in range(4):
            a = wires[i] & guard if mask & 1 else wires[i]
            b = wires[j] & guard if mask & 2 else wires[j]
            global_pairs.setdefault(tuple(sorted((a, b))), (i, j, mask))
            layouts += 1
    symmetric = {(a & b, a | b) for a, b in global_pairs}
    global_tops = maximal(global_pairs, True)
    symmetric_tops = maximal(symmetric, False)
    # Recompute a symmetric signature using disjoint regions of the table.
    # "exactly one" plus "both" determines both AND and OR.
    assert {(both, both | one) for one, both in
            {(a ^ b, a & b) for a, b in global_pairs}} == symmetric
    for both, either in symmetric:
        x, y = both ^ NEGATIVES, either ^ NEGATIVES
        assert any(not (x & ~a or y & ~b) for a, b in symmetric_tops)
    print("guarded layouts", layouts)
    print("global-swap distinct pairs / maximal", len(global_pairs), len(global_tops))
    print("rowwise symmetric signatures / maximal", len(symmetric), len(symmetric_tops))
    classes = {}
    for (a, b), layout in global_pairs.items():
        classes.setdefault((a & b, a | b), []).append(layout)
    for layouts_in_class in classes.values():
        if len(layouts_in_class) > 1:
            print("equal symmetric observations across different global pairs", layouts_in_class)
    print("OR-only signatures", len({either for _, either in symmetric}))


if __name__ == "__main__":
    main()
