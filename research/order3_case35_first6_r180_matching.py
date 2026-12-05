"""Replay the seven operand matchings and the full rank-(6,180) continuation."""
import ast
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
import re

from order3_case35_first5_rank61_replay import FLAGS, ROOT, children, digest, survivors, unions
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_joint_pivots import direct_cover, factorized_solver
from order3_case35_star_packings import PREFIX13, POINT7
from order3_prefix_search import test_rows


def subset_menu(bank, pivots, limit):
    """Project both signs of every column and solve the single and joint covers."""
    def project(column):
        bits = sum(((column >> (52 + r)) & 1) << (52 + i)
                   for i, r in enumerate(pivots))
        return (column & FLAGS) | bits

    projected = tuple(map(project, bank))
    words = children(projected)
    assert sorted(set(map(project, children(bank)))) == words
    factorized = factorized_solver(projected)
    rejected = Counter()
    remaining = []
    for rank, word in enumerate(words):
        tight = []
        for i in range(len(pivots)):
            cost = factorized((word,), (i,))(FLAGS)
            if cost > limit:
                rejected['single'] += 1
                break
            if cost == limit:
                tight.append(i)
        else:
            if tight and direct_cover((*projected, word), tight)(FLAGS) > limit:
                rejected['joint'] += 1
            else:
                remaining.append(rank)
    return projected, words, rejected, remaining, project


def audit_second_root(bank, third):
    pivots = (48, 198, 263, 293, 307, 379)
    _, thirds, rejected, remaining, project = subset_menu(bank, pivots, 18)
    assert [thirds[r] for r in remaining] == [project(third)]
    print('six-pivot third-OR menu', len(thirds), dict(rejected), remaining)
    _, fourths, rejected, remaining, _ = subset_menu((*bank, third), pivots, 17)
    assert not remaining
    print('six-pivot fourth-OR menu', len(fourths), dict(rejected), remaining)


def audit_five_negative_rows(bank):
    pivots = (48, 198, 252, 291, 310)
    projected, words, rejected, remaining, _ = subset_menu(bank, pivots, 17)
    assert not remaining
    factorized = factorized_solver(projected)
    assert rejected == {'single': 4155, 'joint': 205} and len(words) == 4360
    print('five-pivot projection', len(words), dict(rejected))

    # Each deletion weakens this screen enough to leave a column. These
    # witnesses do not assert that the corresponding circuit can be realized.
    for i, rank in enumerate((1926, 2079, 2446, 3058, 3300)):
        word = words[rank]
        left = [j for j in range(len(pivots)) if j != i]
        costs = {j: factorized((word,), (j,))(FLAGS) for j in left}
        tight = tuple(j for j in left if costs[j] == 17)
        assert max(costs.values()) <= 17
        assert not tight or direct_cover((*projected, word), tight)(FLAGS) <= 17
        print('omit pivot', pivots[i], 'screen survivor (five-pivot menu index)', rank)


def replay():
    rows = test_rows()
    assert len(rows) == 520 and all(y == (i < 52) for i, (_, y) in enumerate(rows))
    bank = tuple(sum(((x >> j) & 1) << i for i, (x, _) in enumerate(rows)) for j in range(26))
    for is_and, a, b in (*PREFIX13, *POINT7):
        bank += ((bank[a] & bank[b]) if is_and else (bank[a] | bank[b]),)
    for rank, a, b in [(6, 31, 36), (180, 2, 8)]:
        col = unions(set(bank) | {w & bank[32] for w in bank})[rank]
        assert col == bank[a] | bank[b]
        bank += (col,)
    thirds = children(bank)
    assert thirds[2642] == bank[13] | bank[42]
    previous = json.loads((ROOT / 'case35-first6-rest-thirds-209.json').read_bytes())
    job = next(j for j in previous['jobs'] if j['path'] == [180])
    assert digest(thirds) == job['choices_sha256'] and job['count'] == len(thirds)
    assert survivors(bank, thirds, 18) == job['survivors'] == [2642]
    audit_second_root(bank, thirds[2642])
    bank += (thirds[2642],)
    audit_five_negative_rows(bank)
    words = children(bank)
    terms = canonical_terms(bank)[1]
    pairs = list(combinations_with_replacement(sorted(terms), 2))
    assert sorted({a | b for a, b in pairs}) == words
    cert = json.loads((ROOT / 'case35-first6-r180-matchings-210.json').read_bytes())
    name = 'PlaneCase35FourthOperandMatching'
    stmt = (ROOT.parent / 'statements' / (name + '.txt')).read_text().strip()
    proof = (ROOT.parents[1] / 'lean/PEqualNP/Research' / (name + '.lean')).read_text()
    assert f"theorem PEqualNP.Research.{name} :\n  {stmt} := by" in proof

    def literal(pattern):
        return ast.literal_eval(re.search(pattern, stmt)[1])

    def row(i):
        return sum(((w >> i) & 1) << j for j, w in enumerate(bank))

    assert literal(r'positive : List Nat := (\[.*\])') == [row(i) for i in range(52)]
    assert literal(r'fun r => \((\[.*?\]) : List Nat') == [row(52 + r) for r in cert['pivots']]
    assert literal(r'\((\[\[.*?\]\]) : List') == [[row(i) for i in pack] for pack in cert['packings']]
    print('initial canonical terms, unordered pairs, fourth columns', len(terms), len(pairs), len(words))
    for r, flags in zip(cert['pivots'], cert['packings'], strict=True):
        assert len(set(flags)) == len(flags) == 18 and all(0 <= i < 52 for i in flags)
        assert all(not (row(i) & row(j) & ~row(52 + r)) for i, j in combinations(flags, 2))
        mask = sum(1 << i for i in flags)
        pairs = [(a, b) for a, b in pairs if not ((a | b) >> (52 + r) & 1)
                 and (a & mask).bit_count() == (b & mask).bit_count() == 1 and a & mask != b & mask]
        print('pivot, surviving operand pairs, distinct columns', r, len(pairs), len({a | b for a, b in pairs}))
    remaining = {a | b for a, b in pairs}
    assert [i for i, w in enumerate(words) if w in remaining] == cert['remaining']
    current = json.loads((ROOT / 'case35-first6-fourths-a-210.json').read_bytes())
    job = next(j for j in current['jobs'] if j['path'] == [180, 2642])
    assert job['count'] == len(words) and job['choices_sha256'] == digest(words)
    assert survivors(bank, words, 17) == job['survivors'] == []
    assert job['verdict'] == 'COMPLETE'
    print('closed second rank 180:', len(thirds),'third and', len(words),'fourth choices')


if __name__ == '__main__':
    replay()
