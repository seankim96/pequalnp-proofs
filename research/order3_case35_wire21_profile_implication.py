"""Authenticate the wire-21 implication theorem and find every sufficient pair of earlier branches."""
from itertools import combinations
from pathlib import Path

from order3_case35_joint_profile_minimum import families, inclusion_minimal


def replay():
    root = Path(__file__).resolve().parent
    earlier = (0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20)
    groups, comparisons = families(root / 'results', (*earlier, 21))
    masks = {wire: inclusion_minimal(raw) for wire, raw in groups.items()}
    proof = root.parent / 'lean/PEqualNP/Research/PlaneCase35WireTwentyOneProfileImplication.lean'
    source = proof.read_text()
    for label, wire in [('first', 3), ('second', 14), ('target', 21)]:
        literals = source.split(f'let {label} : List Nat := [', 1)[1].split(']', 1)[0]
        assert tuple(int(token.strip(), 16) for token in literals.split(',')) == masks[wire]

    # A target mask follows from a branch exactly when it contains a source mask.
    # If no source mask is contained, all rows outside the target are a counterexample.
    suppliers = [{wire for wire in earlier if any(s & t == s for s in masks[wire])}
                 for t in masks[21]]
    singles = set.intersection(*suppliers)
    pairs = [p for p in combinations(earlier, 2) if all(c.intersection(p) for c in suppliers)]
    assert not singles and (3, 14) in pairs
    before = inclusion_minimal(set.union(*(groups[w] for w in earlier)))
    assert before == inclusion_minimal(set.union(*groups.values()))
    print('physical comparisons / joint minimal masks', comparisons, len(before))
    print('sufficient single branches / sufficient pairs', len(singles), len(pairs))
    print('pairs', pairs)
    # Each minimal mask in the union must itself occur in an equivalent subfamily.
    # A strictly smaller source mask would contradict its minimality.
    owners = [{wire for wire, raw in groups.items() if mask in raw} for mask in before]
    for size in range(1, len(groups) + 1):
        generators = [subset for subset in combinations(groups, size)
                      if all(row.intersection(subset) for row in owners)]
        if generators:
            print('smallest branch families giving all joint constraints', size, generators)
            break


if __name__ == '__main__':
    replay()
