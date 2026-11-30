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


ARCHIVES = {wire: (checkpoint, digest) for wire, (checkpoint, digest, _) in FRONTIERS.items()}
ARCHIVES.update({
    0: (79, '34f52885f32255555deeed1a61fe0f6b079aa5f1521d030e39f998933cfa3cc4'),
    1: (80, 'bdf754c9438d1a37a18cd99db048b4ac1c017b2ce2cfd277475f15cb3c7cdecd'),
    2: (81, '81cfb759269a6cb7ee55fdc17b1196cd938ce6f7f22d23634e9f75c86d43a832'),
})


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
        checkpoint, digest = ARCHIVES[wire]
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
    overall = 0
    for n in range(optimum - len(forced_rows) + 1):
        signatures = Counter()
        for positives in combinations(optional, n):
            selected = fixed | sum(1 << r for r in positives)
            signatures[inclusion_minimal(m >> 52 for m in masks if not m & selected)] += 1
        negatives = optimum - len(forced_rows) - n
        total = sum(mult * completions(sig, (1 << 468) - 1, negatives)
                    for sig, mult in signatures.items() if 0 not in sig)
        overall += total
        print('positives / negatives / joint suites', len(forced_rows) + n, negatives, total)
    return overall


def check_extensions(path, branches, minimal, forced, optimum, total):
    rows = set(forced)
    suites = set()
    extensions = json.loads(path.read_text())
    for extension in extensions:
        suite = frozenset(rows.union(extension))
        assert len(suite) == optimum and len(extension) == optimum - len(rows)
        assert all(0 <= r < 520 for r in suite)
        bits = sum(1 << r for r in suite)
        assert all(bits & mask for mask in minimal)
        suites.add(suite)
    assert len(suites) == len(extensions) == total
    print('rows common to all optima / rows in their union',
          len(frozenset.intersection(*suites)), len(frozenset.union(*suites)))
    # A family has the same covering suites of every size iff it supplies
    # every inclusion-minimal mask. Otherwise the complement of a missing
    # mask is a suite that covers the family and fails the full instance.
    suppliers = [{wire for wire, masks in branches.items() if m in masks} for m in minimal]
    for size in range(1, len(branches) + 1):
        equivalent = [group for group in combinations(branches, size)
                      if all(owners.intersection(group) for owners in suppliers)]
        if equivalent:
            print('smallest equivalent branch families', equivalent)
            break


def check_unlisted_suite(solver, masks, forced, optimum, extensions):
    """Block the supplied optimum suites, then search for an additional suite."""
    from order3_prefix_search import Encoding
    from subprocess import run, TimeoutExpired
    from tempfile import TemporaryDirectory

    model = Encoding((), 0)
    variables = [model.fresh() for _ in range(520)]
    for mask in masks:
        model.clause(*(x for r, x in enumerate(variables) if mask >> r & 1))
    for r in forced:
        model.clause(variables[r])
    # Forward implications force the kth counter bit on every prefix with k
    # selected optional rows. Forbidding overflow enforces the cardinality cap.
    overflow = optimum - len(forced) + 1
    previous = [True] + [False] * overflow
    for r, x in enumerate(variables):
        if r in forced:
            continue
        current = [True] + [model.fresh() for _ in range(overflow)]
        for k in range(1, overflow + 1):
            if previous[k] is not False:
                model.clause(-previous[k], current[k])
            if previous[k - 1] is not False:
                clause = [-x, current[k]]
                if previous[k - 1] is not True:
                    clause.append(-previous[k - 1])
                model.clause(*clause)
        previous = current
    model.clause(-previous[-1])
    suites = json.loads(extensions.read_text())
    for ext in suites:
        model.clause(*(-variables[r] for r in ext))

    with TemporaryDirectory() as tmp:
        path = Path(tmp) / 'unlisted.cnf'
        for label, clauses in [('all but last blocked', model.clauses[:-1]),
                               ('all blocked', model.clauses)]:
            with path.open('w') as out:
                print('p cnf', model.variables, len(clauses), file=out)
                for clause in clauses:
                    print(*clause, 0, file=out)
            try:
                result = run([str(solver), '-q', str(path)], capture_output=True,
                             text=True, timeout=120)
            except TimeoutExpired:
                print(label, 'UNKNOWN (120 s)')
                continue
            if result.returncode == 10:
                selected = {int(v) - 1 for line in result.stdout.splitlines()
                            if line.startswith('v ') for v in line.split()[1:]
                            if 0 < int(v) <= 520}
                assert len(selected) <= optimum and set(forced) <= selected
                bits = sum(1 << r for r in selected)
                assert all(bits & m for m in masks)
                assert label == 'all but last blocked' and selected == set(forced).union(suites[-1])
                print(label, 'SAT, expected suite recovered')
            elif result.returncode == 20:
                assert label == 'all blocked'
                print(label, 'UNSAT')
            else:
                raise RuntimeError(f'CaDiCaL exited with {result.returncode}')


def replay(path, branch_bound, extensions=None, solver=None):
    cert = json.loads(path.read_text())
    branches, count = families(path.parent, cert['wires'])
    masks = set.union(*branches.values())
    minimal = inclusion_minimal(masks)
    theorem = cert.get('theorem', 'PlaneCase35SevenBranchProfileMinimum')
    assert theorem in ('PlaneCase35SevenBranchProfileMinimum', 'PlaneCase35ElevenBranchTestBalance', 'PlaneCase35TwelveBranchTestBalance')
    module = Path(__file__).resolve().parents[1] / 'lean/PEqualNP/Research' / (theorem + '.lean')
    literal = module.read_text().split('let raw : List Nat := [', 1)[1].split(']', 1)[0]
    assert minimal == tuple(int(token.strip(), 16) for token in literal.split(','))
    print('branches / comparisons / distinct / minimal', len(branches), count, len(masks), len(minimal))
    if 'extension' in cert:
        step = cert['extension']
        parent = [ms for wire, ms in branches.items() if wire != step['added_wire']]
        previous = set(inclusion_minimal(set.union(*parent)))
        singletons = {1 << r for r in step['required_rows']}
        assert step['added_wire'] in branches and previous.isdisjoint(singletons)
        assert set(minimal) == previous | singletons
        print('additional singleton requirements', step['required_rows'])
    optimum = verify_minimum(cert, masks)
    total = count_suites(minimal, cert['forced'], optimum)
    if extensions is not None:
        check_extensions(extensions, branches, minimal, cert['forced'], optimum, total)
        if solver is not None:
            check_unlisted_suite(solver, minimal, cert['forced'], optimum, extensions)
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
    parser.add_argument('--extensions', type=Path)
    parser.add_argument('--solver', type=Path, help='cross-check completeness of the listed extensions')
    args = parser.parse_args()
    if args.solver and not args.extensions:
        parser.error('--solver requires --extensions')
    replay(args.certificate, args.branch_bound, args.extensions, args.solver)
