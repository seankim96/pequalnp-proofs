"""Replay the two-pivot OR obstruction after first grant 1584."""
import gzip
import hashlib
import json
import re
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant_search import extend_terms, maximal
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_joint_pivots import canonical_cover, direct_cover
from order3_case35_h19_masked_point_pairs import parent_pool


PIVOTS = (46, 48)
PACKS = (
    (4, 8, 17, 14, 9, 25, 31, 34, 11, 41, 16, 51, 30, 20, 10, 37, 44, 1),
    (4, 13, 31, 34, 30, 20, 14, 43, 16, 49, 15, 37, 18, 8, 12, 24, 44, 1),
    (8, 11, 14, 15, 4, 13, 31, 34, 30, 20, 10, 37, 41, 16, 49, 9, 24, 44, 1),
)
ROOT = Path(__file__).resolve().parent.parent


def transpose(bank, row):
    return sum(((word >> row) & 1) << column for column, word in enumerate(bank))


def pair_tests(bank):
    """Every pair needs one negative row containing its common input bits."""
    for flags, rows in zip(PACKS, ((46,), (48,), PIVOTS), strict=True):
        assert len(flags) == len(set(flags)) and all(0 <= f < 52 for f in flags)
        for i, j in combinations(flags, 2):
            common = transpose(bank, i) & transpose(bank, j)
            witnesses = [52 + r for r in rows if common & ~transpose(bank, 52+r) == 0]
            assert witnesses
            yield (1 << i) | (1 << j), sum(1 << r for r in witnesses)


def find_pack(adjacency, target, node_limit):
    """Return a clique of the requested size or an honest bounded verdict."""
    nodes = 0

    def visit(mask, need):
        nonlocal nodes
        nodes += 1
        if nodes > node_limit:
            raise TimeoutError
        if need == 0:
            return ()
        # Independent color classes give an upper bound for each prefix.
        vertices = []
        colors = []
        color = 0
        todo = mask
        while todo:
            color += 1
            available = todo
            while available:
                bit = available & -available
                i = bit.bit_length() - 1
                vertices.append(i)
                colors.append(color)
                todo ^= bit
                available &= todo & ~adjacency[i]
        for i, bound in reversed(list(zip(vertices, colors))):
            if bound < need:
                break
            tail = visit(mask & adjacency[i], need-1)
            if tail is not None:
                return (i, *tail)
            mask &= ~(1 << i)
        return None

    try:
        clique = visit((1 << 52) - 1, target)
    except TimeoutError:
        return 'UNKNOWN', ()
    return ('FOUND', clique) if clique is not None else ('NO_PACK', ())


def adapt(bank, choices, missed):
    baseline = [transpose(bank, i) for i in range(520)]
    checks = ((18, (46,)), (18, (48,)), (19, PIVOTS))
    base_edges = []
    for _, rows in checks:
        edges = []
        for i, j in combinations(range(52), 2):
            common = baseline[i] & baseline[j]
            witnesses = sum(1 << (52+r) for r in rows if common & ~baseline[52+r] == 0)
            if witnesses:
                edges.append((i, j, (1 << i) | (1 << j), witnesses))
        base_edges.append(edges)
    cache = {}
    certificates = {}
    statuses = Counter()
    node_limit = 20000
    for rank in missed:
        word = choices[rank]
        packs = []
        for (size, rows), edges in zip(checks, base_edges, strict=True):
            adj = [0]*52
            for i, j, pair, witnesses in edges:
                if word & pair != pair or word & witnesses:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
            key = size, tuple(adj)
            if key not in cache:
                cache[key] = find_pack(adj, size, node_limit)
            verdict, flags = cache[key]
            if verdict != 'FOUND':
                statuses[verdict] += 1
                break
            # Rebuild the full 45-bit rows for an independent witness test.
            joined = (*bank, word)
            ps = [transpose(joined, i) for i in flags]
            ns = [transpose(joined, 52+r) for r in rows]
            assert len(set(flags)) == size
            assert all(any(a & b & ~n == 0 for n in ns) for a, b in combinations(ps, 2))
            packs.append(flags)
        else:
            certificates[rank] = packs
    return dict(node_limit_per_graph=node_limit, other_statuses=statuses,
                additional_certificates=certificates)


def more_pivots(bank, choices, missed):
    pivots = (46, 48, 198, 200, 377, 379)
    sizes = (18, 19)
    budget = 20000
    cache = {}
    verified = {}
    outcomes = Counter()
    projected = [transpose(bank, r) for r in range(520)]

    def search(ps, ns, size):
        adjacency = [0]*52
        for j in range(52):
            for i in range(j):
                common = ps[i] & ps[j]
                if any(common & ~n == 0 for n in ns):
                    adjacency[i] |= 1 << j
                    adjacency[j] |= 1 << i
        key = size, tuple(adjacency)
        if key not in cache:
            cache[key] = find_pack(adjacency, size, budget)
        return cache[key]

    for rank in missed:
        word = choices[rank]

        def row_mask(r):
            return projected[r] | (((word >> r) & 1) << len(bank))

        positives = [row_mask(i) for i in range(52)]
        singles = {}
        expired = False
        for r in pivots:
            status, flags = search(positives, [row_mask(52+r)], sizes[0])
            if status == 'FOUND':
                singles[r] = flags
            expired |= status == 'UNKNOWN'
        status, joint = search(positives, [row_mask(52+r) for r in singles], sizes[1])
        if status != 'FOUND':
            outcomes['UNKNOWN' if expired or status == 'UNKNOWN' else 'NO_PACK'] += 1
            continue
        joined = (*bank, word)
        for size, flags, rows in [*((18, f, [r]) for r, f in singles.items()),
                                  (19, joint, list(singles))]:
            assert len(set(flags)) == size
            ps = [transpose(joined, f) for f in flags]
            ns = [transpose(joined, 52+r) for r in rows]
            assert all(any(a & b & ~n == 0 for n in ns) for a, b in combinations(ps, 2))
        verified[rank] = dict(singletons=singles, joint=joint)
    return dict(candidate_pivots=pivots, node_limit_per_graph=budget,
                additional_certificates=verified, other_statuses=outcomes)


def exact_residual_covers(bank, terms, choices, missed):
    # Every still-tight singleton forces all 17 ORs to reject that pivot.
    # The common-pivot pullback allows at most 18 clean initial terms.
    costs = [cover_solver(bank, r)(FLAGS) for r in range(468)]
    assert max(costs) == 18
    hard = [r for r, cost in enumerate(costs) if cost == 18]
    records = []
    for rank in missed:
        wire = choices[rank]
        extended = (*bank, wire)
        rows = [r for r in hard if cover_solver(extended, r)(FLAGS) == 18]
        minimum = None
        if rows:
            forbidden = sum(1 << (52+r) for r in rows)
            candidates = (t for t in extend_terms(terms, wire) if not t & forbidden)
            minimum = canonical_cover(candidates)(FLAGS)
            assert minimum == direct_cover(extended, rows)(FLAGS)
        records.append([rank, rows, minimum])
    return dict(initial_tight_rows=hard, records=records)


def main():
    archive = ROOT / 'research/results/case35-first-or-envelopes-160.json.gz'
    parent = ROOT / 'research/results/case35-grant1479-packing-168.json.gz'
    previous = json.loads(gzip.decompress(parent.read_bytes()))
    raw = gzip.decompress(archive.read_bytes())
    assert hashlib.sha256(raw).hexdigest() == previous['parent_inflated_sha256']
    bank = (*parent_pool(), int(json.loads(raw)[1584], 16))
    _, terms = canonical_terms(bank)
    choices = maximal({a | b for a, b in combinations_with_replacement(terms, 2)})
    assert choices[0] == bank[26] | bank[41]
    fixed = (*bank, choices[0])
    source = (ROOT / 'lean/PEqualNP/Research/PlaneGrant1584CircuitOrLowerBound.lean').read_text()
    for name, rows in [('positives', range(52)), ('pivots', [52+r for r in PIVOTS]),
                       *((f'pack{i}', flags) for i, flags in enumerate(PACKS))]:
        found = re.search(r'def ' + name + r' : List Nat := (\[[^\n]*\])', source)
        assert json.loads(found.group(1)) == [transpose(fixed, r) for r in rows]
    # A new bit destroys a pair witness only if both flags carry it and every
    # old witness is false on it. The check is exact for these fixed packings.
    tests = list(pair_tests(bank))
    assert len(tests) == 2 * 153 + 171
    passed = [i for i, z in enumerate(choices)
              if all(z & pair != pair or z & witnesses for pair, witnesses in tests)]
    # Independently rebuild each projected bank and test the common bits on
    # all 477 pairs. Also record which packings fail for unsuccessful ranks.
    baseline = [transpose(bank, row) for row in range(520)]
    high_bit = 1 << len(bank)
    direct = []
    failures = Counter()
    for rank, word in enumerate(choices):
        def row_mask(row):
            return baseline[row] | (high_bit if word >> row & 1 else 0)

        failed = []
        for label, flags, rows in zip(('46', '48', 'joint'), PACKS,
                                     ((46,), (48,), PIVOTS), strict=True):
            values = [row_mask(f) for f in flags]
            negatives = [row_mask(52+r) for r in rows]
            if any(all((a & b) & ~n for n in negatives) for a, b in combinations(values, 2)):
                failed.append(label)
        if failed:
            failures[','.join(failed)] += 1
        else:
            direct.append(rank)
    assert direct == passed and 0 in passed
    missed = sorted(set(range(len(choices))) - set(passed))
    adaptive = adapt(bank, choices, missed)
    left = sorted(set(missed) - adaptive['additional_certificates'].keys())
    expanded = more_pivots(bank, choices, left)
    rest = sorted(set(left) - expanded['additional_certificates'].keys())
    exact = exact_residual_covers(bank, terms, choices, rest)
    print(json.dumps(dict(first=1584, fixed_second_rank=0, second_wires=[26,41],
                          pivot_rows=PIVOTS, pack_sizes=list(map(len, PACKS)),
                          pair_checks=len(tests), second_choices=len(choices),
                          failed_pack_counts=failures, passing_ranks=passed,
                          adaptive=adaptive, expanded=expanded, exact=exact), separators=(',', ':')))


if __name__ == '__main__':
    main()
