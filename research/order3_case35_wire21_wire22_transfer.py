"""Replay the literal transfer theorem for wire-21 and wire-22 comparison tests."""
from pathlib import Path

from order3_case35_joint_profile_minimum import families, inclusion_minimal


def replay():
    root = Path(__file__).resolve().parent
    families_by_wire, comparisons = families(root / 'results', (21, 22))
    proof = root.parent / 'lean/PEqualNP/Research/PlaneCase35WireTwentyOneTwentyTwoTransfer.lean'
    source = proof.read_text()
    tests = {}
    singles = {}
    for wire, label in ((21, 'first'), (22, 'second')):
        tests[wire] = inclusion_minimal(families_by_wire[wire])
        literal = source.split(f'let {label} : List Nat := [', 1)[1].split(']', 1)[0]
        assert tuple(int(word.strip(), 16) for word in literal.split(',')) == tests[wire]
        singles[wire] = {r for r in range(520) if 1 << r in tests[wire]}

    required = singles[21] | singles[22]
    fixed = source.split('let fixed : Finset (Fin 520) := {', 1)[1].split('}', 1)[0]
    assert required == {int(word.strip()) for word in fixed.split(',')}
    assert required == set(range(52)) - {24, 25, 27}
    rows = sum(1 << r for r in required)
    for earlier, later in ((21, 22), (22, 21)):
        assert all(m & rows for m in families_by_wire[later])
        # A requirement is implied iff it contains a source requirement.
        missing = {m for m in tests[later] if not any(a & m == a for a in tests[earlier])}
        extra = sorted(singles[later] - singles[earlier])
        assert missing == {1 << r for r in extra}
        print('source / target / additional required rows', earlier, later, extra)
    print('comparisons / jointly necessary and sufficient rows', comparisons, len(required))


if __name__ == '__main__':
    replay()
