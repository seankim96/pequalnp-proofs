"""Find the fewest negative rows reproducing the fourth-OR cover screen at (8,369,2523)."""
from functools import lru_cache
from itertools import combinations
import argparse
import json
from pathlib import Path


from order3_case35_first6_r180_matching import subset_menu
from order3_case35_first8_transversals import children, root_bank
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_joint_pivots import direct_cover, factorized_solver, support_cover


def find_minimum():
    import numpy as np

    bank = root_bank()
    bank += (children(bank)[2523],)
    words = children(bank)
    # Appending a column cannot increase a single-pivot cover minimum.
    # All strict and tight conditions are thus confined to these pivots.
    tests = []
    for r in range(468):
        solve = cover_solver(bank, r)
        cost = solve(FLAGS)
        if cost >= 17:
            tests.append((r, cost, solve))
    pivots = [r for r, _, _ in tests]
    joint = factorized_solver(bank)
    table = []
    for rank, w in enumerate(words):
        strict = tight = 0
        for i, (r, base, solve) in enumerate(tests):
            cost = base if w >> (52 + r) & 1 else min(base, 1 + solve(FLAGS & ~w))
            if cost > 17:
                strict |= 1 << i
            elif cost == 17:
                tight |= 1 << i
        table.append((rank, strict, tight))
    table.sort(key=lambda t: (t[1].bit_count(), t[2].bit_count(), t[0]))
    full = (1 << len(tests)) - 1

    def indices(mask):
        return [p for i, p in enumerate(pivots) if mask >> i & 1]

    @lru_cache(maxsize=65536)
    def joint_fails(rank, relevant):
        return bool(relevant) and joint((words[rank],), tuple(indices(relevant)))(FLAGS) > 17

    def rejected(row, mask):
        rank, strict, tight = row
        return bool(strict & mask) or joint_fails(rank, tight & mask)

    # A surviving word on a larger suite also survives every subset. Store
    # this witness to prune many candidate suites at once. Exactly k elements
    # suffice to test all sizes up to k, since the screen is monotone.
    witnesses = []
    def search(k):
        assert len(tests) <= 64
        bits = [1 << i for i in range(len(tests))]
        candidates = np.fromiter(map(sum, combinations(bits, k)), dtype=np.uint64)
        total = len(candidates)
        for _, mask in witnesses:
            candidates = candidates[(candidates & np.uint64(full ^ mask)) != 0]
        while candidates.size:
            trial = int(candidates[0])
            survivor = next((row for row in table if not rejected(row, trial)), None)
            if survivor is None:
                return dict(size=k, candidates=total, witness_suite=indices(trial))
            expanded = trial
            for i in range(len(tests)):
                enlarged = expanded | (1 << i)
                if not rejected(survivor, enlarged):
                    expanded = enlarged
            assert trial & ~expanded == 0 and not rejected(survivor, expanded)
            witnesses.append((survivor[0], expanded))
            candidates = candidates[(candidates & np.uint64(full ^ expanded)) != 0]
        return dict(size=k, candidates=total, witness_suite=None)

    known = [46, 48, 197, 200, 254, 306, 316]
    upper = sum(1 << pivots.index(r) for r in known)
    assert all(rejected(row, upper) for row in table)
    best = known
    history = []
    for k in range(len(known)-1, 0, -1):
        status = search(k)
        history.append(status)
        if status['witness_suite'] is None:
            break
        best = status['witness_suite']
    _, projected, reasons, remaining, _ = subset_menu(bank, best, 17)
    assert not remaining
    return dict(path=[8,369,2523], cover_limit=17, relevant_pivots=pivots,
                minimum=best, history=history, projected_outputs=len(projected),
                rejected=dict(reasons), negative_witnesses=[
                    dict(rank=rank, negatives=indices(mask)) for rank, mask in witnesses])


def audit(path):
    """Verify the positive certificate and all lower-bound witnesses directly."""
    data = json.loads(path.read_bytes())
    limit = data['cover_limit']
    assert data['path'] == [8, 369, 2523] and limit == 17
    bank = root_bank()
    bank += (children(bank)[2523],)
    words = children(bank)

    def single(columns, pivot):
        return support_cover({w & FLAGS for w in columns if not w >> (52 + pivot) & 1})(FLAGS)

    pivots = [p for p in range(468) if single(bank, p) >= limit]
    assert pivots == data['relevant_pivots']
    suite = data['minimum']
    assert sorted(set(suite)) == suite and set(suite) <= set(pivots)
    _, menu, counts, surviving, _ = subset_menu(bank, suite, limit)
    assert len(menu) == data['projected_outputs'] and dict(counts) == data['rejected']
    assert not surviving

    # A smaller successful set would have to hit every complement.
    # Rebuild the costs on each indicated word and its full surviving suite.
    complements = set()
    for witness in data['negative_witnesses']:
        rank, subset = witness['rank'], witness['negatives']
        assert 0 <= rank < len(words) and sorted(set(subset)) == subset
        assert set(subset) <= set(pivots)
        cols = (*bank, words[rank])
        costs = {p: single(cols, p) for p in subset}
        assert all(c <= limit for c in costs.values())
        tight = [p for p, c in costs.items() if c == limit]
        assert not tight or direct_cover(cols, tight)(FLAGS) <= limit
        complements.add(frozenset(set(pivots) - set(subset)))

    @lru_cache(None)
    def can_hit(clauses, budget):
        if not clauses:
            return True
        if budget == 0:
            return False
        smallest = min(clauses, key=lambda c: (len(c), sorted(c)))
        return any(can_hit(frozenset(c for c in clauses if p not in c), budget - 1)
                   for p in smallest)

    assert not can_hit(frozenset(complements), len(suite)-1)
    return dict(minimum_size=len(suite), negatives=suite, relevant=len(pivots),
                witnesses=len(data['negative_witnesses']), checked_subproblems=can_hit.cache_info().misses,
                projected_outputs=len(menu), rejected=dict(counts))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit', type=Path)
    path = parser.parse_args().audit
    result = audit(path) if path else find_minimum()
    print(json.dumps(result, separators=(',', ':')))
