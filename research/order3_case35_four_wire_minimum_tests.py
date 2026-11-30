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
    name = {24: 'Four', 25: 'Five', 26: 'Six', 27: 'Seven'}[last]
    path = Path(__file__).resolve().parents[1] / f'lean/PEqualNP/Research/PlaneCase35{name}WireMinimumTests.lean'
    text = path.read_text()
    def literal(label, end):
        return ast.literal_eval(text.split(label, 1)[1].split(end, 1)[0].strip())
    assert list(masks) == literal('let raw : List Nat := ', 'let covers' if last == 27 else 'let fixed')
    if last == 27:
        from itertools import combinations
        from order3_case35_joint_profile_minimum import count_suites, min_profile_count
        _, _, prior_fixed, prior_residual, _ = instance(26)
        assert set(prior_fixed) == set(fixed)
        allowed = sorted(set(range(520)) - set(fixed))
        old_pairs = {(x, y) for x, y in combinations(allowed, 2)
                     if all(m & ((1 << x) | (1 << y)) for m in prior_residual)}
        valid = set()
        for x, y in combinations(allowed, 2):
            selected = (1 << x) | (1 << y)
            remaining = [m for m in residual if not m & selected]
            assert remaining  # No two rows suffice.
            third = remaining[0]
            for mask in remaining[1:]:
                third &= mask
            third &= ~((1 << (y + 1)) - 1)
            while third:
                bit = third & -third
                valid.add((x, y, bit.bit_length() - 1))
                third ^= bit
        assert valid and all(x >= 52 for x, _, _ in valid)
        assert len(valid) == count_suites(masks, fixed, len(fixed) + 3)
        extendible = set()
        additions = set()
        for triple in valid:
            prior = set(combinations(triple, 2)) & old_pairs
            assert len(prior) == 1
            pair = prior.pop()
            extendible.add(pair)
            additions.update(set(triple) - set(pair))
        print('comparisons / minimal masks / mandatory / residual / minimum / optimum triples',
              comparisons, len(masks), len(fixed), len(residual), len(fixed) + 3, len(valid))
        print('previous pairs / extendible pairs / triples containing a previous pair',
              len(old_pairs), len(extendible), len(valid))
        assert additions.isdisjoint({r for pair in extendible for r in pair})
        assert valid == {tuple(sorted((*pair, z))) for pair in extendible for z in additions}
        print('all combinations of extendible pairs and third rows work', sorted(additions))
        directory = Path(__file__).resolve().parent / 'results'
        data, _ = families(directory, range(21, 28))
        witness = set(fixed).union(next(iter(valid)))
        bits = sum(1 << r for r in witness)
        for wire in range(21, 27):
            pair_masks = inclusion_minimal(set(data[wire]) | set(data[27]))
            singles = [m for m in pair_masks if m.bit_count() == 1]
            other = [m for m in pair_masks if m.bit_count() > 1]
            assert all(m & bits for m in pair_masks)
            assert all(not m & sum(singles) for m in other)
            extra_count = min_profile_count(other)
            print('wire pair / forced rows / additional minimum / total',
                  (wire, 27), len(singles), extra_count,
                  len(singles) + extra_count)
        return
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
    parser.add_argument("--last", type=int, choices=(24, 25, 26, 27), default=24)
    replay(parser.parse_args().last)
