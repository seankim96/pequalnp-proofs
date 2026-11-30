"""Rebuild the joint row requirements for the guarded wire-19 branches starting at wire 21."""
import ast
from pathlib import Path

from order3_case35_joint_profile_minimum import families, inclusion_minimal


def instance(last=24):
    root = Path(__file__).resolve().parent
    data, comparisons = families(root / 'results', range(21, last + 1))
    masks = inclusion_minimal(set().union(*data.values()))
    fixed = [m.bit_length() - 1 for m in masks if m.bit_count() == 1]
    fixed_bits = sum(1 << r for r in fixed)
    residual = [m for m in masks if not m & fixed_bits]
    assert residual
    extra = [r for r in range(520) if all(m >> r & 1 for m in residual)]
    return comparisons, masks, fixed, residual, extra


def replay(last=24):
    comparisons, masks, fixed, residual, extra = instance(last)
    name = {24: 'Four', 25: 'Five', 26: 'Six'}[last]
    path = Path(__file__).resolve().parents[1] / f'lean/PEqualNP/Research/PlaneCase35{name}WireMinimumTests.lean'
    text = path.read_text()
    def literal(label, end):
        return ast.literal_eval(text.split(label, 1)[1].split(end, 1)[0].strip())
    assert list(masks) == literal('let raw : List Nat := ', 'let fixed')
    if last == 26:
        assert set(fixed) == literal('let fixed : Finset (Fin 520) := ', 'let left')
        a, b, c, d = residual
        def rows(bits):
            return {i for i in range(520) if bits >> i & 1}
        left, right, marked = rows(a), rows(b & c), rows(d)
        for label, next_label, values in [('left','right',left), ('right','marked',right),
                                          ('marked','covers',marked)]:
            assert values == literal(f'let {label} : Finset (Fin 520) := ', 'let ' + next_label)
        assert a & (b | c) == 0 and not extra
        pairs = {(x, y) for x in left for y in right if x in marked or y in marked}
        from itertools import combinations
        possible = set(range(520)) - set(fixed)
        brute = {(x,y) for x,y in combinations(sorted(possible),2)
                 if all(mask & ((1 << x) | (1 << y)) for mask in residual)}
        assert {tuple(sorted(pair)) for pair in pairs} == brute
        assert all(min(pair) >= 52 for pair in pairs)
        print('physical comparisons / minimal masks / mandatory rows / residual masks / minimum / suites',
              comparisons, len(masks), len(fixed), len(residual), len(fixed) + 2, len(pairs))
        return
    assert set(fixed) == literal('let fixed : Finset (Fin 520) := ', 'let extra')
    assert set(extra) == literal('let extra : Finset (Fin 520) := ', 'let covers')
    assert all(r >= 52 for r in extra)
    print('physical comparisons / minimal masks / mandatory rows / residual masks / optimal extensions',
          comparisons, len(masks), len(fixed), len(residual), len(extra))


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, choices=(24, 25, 26), default=24)
    replay(parser.parse_args().last)
