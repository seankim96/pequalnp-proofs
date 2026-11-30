"""Verify a shared minimum row suite across authenticated case-35 guarded-wire frontiers."""
import argparse
from collections import Counter
from functools import lru_cache
from math import comb
import json
from itertools import combinations
from pathlib import Path

from order3_case35_mask_three_profile_minimum import FRONTIERS, inclusion_minimal
from order3_case35_two_row_obstructions import NEG, POS, frontier, minimum_row_set, prefix_sources


def min_profile_count(masks):
    # Two rows with the same incidence are interchangeable. A column with
    # strictly greater incidence can replace the smaller one at unit cost.
    columns = {sum(1 << k for k, m in enumerate(masks) if m >> r & 1)
               for r in range(520)}
    maximal = sorted(c for c in columns if not any(c != d and c & d == c for d in columns))
    reduced = {sum(1 << j for j, col in enumerate(maximal) if col >> k & 1)
               for k in range(len(masks))}
    assert len(maximal) <= 520
    return len(minimum_row_set(reduced)[0])


def families(directory, branches):
    wires = prefix_sources()
    guard = wires[32]
    families = {}
    comparisons = 0
    for wire in branches:
        checkpoint, digest, _ = FRONTIERS[wire]
        archive = directory / f'case35-h19-{wire}-19-mask2-postmask-frontier-{checkpoint}.json.gz'
        left, right = frontier(archive, digest)
        donors = [*wires, wires[wire] | (wires[19] & guard)]
        outputs = [v for donor in donors for v in (donor, donor & guard)]
        comparisons += len(left | right) * len(outputs)
        families[wire] = {(POS & target & ~v) | (NEG & v & ~target)
                          for target in left | right for v in outputs}
    return families, comparisons


def verify_minimum(cert, masks):
    rows, forced = cert['rows'], cert['forced']
    for indices in (rows, forced):
        assert len(set(indices)) == len(indices) and all(0 <= r < 520 for r in indices)
    chosen = sum(1 << r for r in rows)
    fixed = sum(1 << r for r in forced)
    assert all(m & chosen for m in masks)
    assert all(1 << r in masks for r in forced)
    residual = [int(m, 16) for m in cert['residual']]
    assert all(m in masks and not fixed & m for m in residual)
    extra = min_profile_count(residual)
    assert len(forced) + extra == len(rows)
    print('forced / additional / exact joint minimum', len(forced), extra, len(rows))

    return len(rows)


def count_suites(masks, forced_rows, optimum):
    """Partition completions by the first selected row of a missed requirement."""
    @lru_cache(maxsize=200_000)
    def completions(requirements, available, size):
        if not requirements:
            return comb(available.bit_count(), size)
        if size == 0:
            return 0
        if size == 1:
            for mask in requirements:
                available &= mask
            return available.bit_count()
        choices = min((available & m for m in requirements), key=int.bit_count)
        total = 0
        while choices:
            bit = choices & -choices
            choices ^= bit
            available ^= bit
            missed = tuple(m for m in requirements if not m & bit)
            total += completions(missed, available, size - 1)
        return total

    assert all(r < 52 for r in forced_rows)
    fixed = sum(1 << r for r in forced_rows)
    optional = sorted(set(range(52)) - set(forced_rows))
    for n in range(optimum - len(forced_rows) + 1):
        signatures = Counter()
        for positives in combinations(optional, n):
            selected = fixed | sum(1 << r for r in positives)
            signatures[inclusion_minimal(m >> 52 for m in masks if not m & selected)] += 1
        negatives = optimum - len(forced_rows) - n
        total = sum(mult * completions(sig, (1 << 468) - 1, negatives)
                    for sig, mult in signatures.items() if 0 not in sig)
        print('positives / negatives / joint suites', len(forced_rows) + n, negatives, total)


def replay(path, branch_bound):
    cert = json.loads(path.read_text())
    branches, count = families(path.parent, cert['wires'])
    masks = set.union(*branches.values())
    minimal = inclusion_minimal(masks)
    module = Path(__file__).resolve().parents[1] / 'lean/PEqualNP/Research/PlaneCase35SevenBranchProfileMinimum.lean'
    literal = module.read_text().split('let raw : List Nat := [', 1)[1].split(']', 1)[0]
    assert minimal == tuple(int(token.strip(), 16) for token in literal.split(','))
    print('branches / comparisons / distinct / minimal', len(branches), count, len(masks), len(minimal))
    optimum = verify_minimum(cert, masks)
    count_suites(minimal, cert['forced'], optimum)
    if branch_bound is None:
        return
    data = json.loads(branch_bound.read_text())
    tight = data['tight']
    group = tight['wires']
    assert len(set(group)) == len(group)
    assert verify_minimum(tight, set.union(*(branches[k] for k in group))) == optimum
    # By monotonicity, all smaller groups extend to one of the tested groups.
    expected = set(combinations(sorted(branches), len(group) - 1))
    for subset, rows in data['smaller']:
        expected.remove(tuple(subset))
        assert len(set(rows)) < optimum and all(0 <= r < 520 for r in rows)
        suite = sum(1 << r for r in set(rows))
        assert all(m & suite for k in subset for m in branches[k])
    assert not expected
    print('least branches retaining joint minimum / witness', len(group), group)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--branch-bound', type=Path)
    args = parser.parse_args()
    replay(args.certificate, args.branch_bound)
