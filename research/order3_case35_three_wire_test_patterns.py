"""Check the three Lean mask lists against their physical frontiers and identify all compatible branches."""
import ast
from itertools import combinations
from pathlib import Path

from order3_case35_joint_profile_minimum import families, inclusion_minimal


def replay():
    root = Path(__file__).resolve().parent
    wires = (0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 21, 22, 23)
    data, total = families(root / 'results', wires)
    proof = root.parent / 'lean/PEqualNP/Research/PlaneCase35ThreeWireTestPatterns.lean'
    source = proof.read_text()
    literal = source.split('let tests : Array (List Nat) := #', 1)[1].split('let fixed', 1)[0]
    group = (21, 22, 23)
    assert ast.literal_eval(literal.strip()) == [list(inclusion_minimal(data[w])) for w in group]
    fixed = set(range(52)) - {24, 25, 27}
    bitset = sum(1 << i for i in fixed)
    compatible = tuple(w for w in wires if all(m & bitset for m in data[w]))
    assert compatible == group
    for w in group:
        missing = sorted(i for i in fixed if 1 << i not in data[w])
        print('wire / rows without a singleton requirement', w, missing)
    for i, j in combinations(group, 2):
        assert set(inclusion_minimal(data[i] | data[j])) == {1 << r for r in fixed}
    print('branches / physical comparisons / branches passed by fixed suite', len(data), total, compatible)


if __name__ == '__main__':
    replay()
