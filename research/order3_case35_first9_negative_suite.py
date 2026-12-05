"""Compute and replay a smallest negative suite eliminating the third OR at (9,81)."""
import argparse
import json
from functools import lru_cache
from pathlib import Path

from order3_case35_first5_rank61_replay import FLAGS, children, unions
from order3_case35_first6_r180_matching import subset_menu
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import cover_solver
from order3_case35_joint_pivots import direct_cover, factorized_solver


def root():
    bank = tuple(parent_pool())
    for rank in (9, 81):
        menu = unions(set(bank) | {w & bank[32] for w in bank})
        bank += (menu[rank],)
    return bank


def hitting_set(clauses, budget):
    """Exact budgeted hitting set. Every solution must hit the shortest block."""
    @lru_cache(None)
    def choose(active, k):
        if not active:
            return 0
        if not k:
            return None
        bits = min(active, key=lambda s: (s.bit_count(), s))
        while bits:
            bit = bits & -bits
            child = choose(tuple(c for c in active if not c & bit), k-1)
            if child is not None:
                return child | bit
            bits ^= bit
        return None
    return choose(tuple(sorted(set(clauses))), budget)


def optimize():
    bank = root()
    words = children(bank)
    tests = []
    for r in range(468):
        solve = cover_solver(bank, r)
        base = solve(FLAGS)
        if base >= 18:
            tests.append((r, base, solve))
    pivots = [r for r, _, _ in tests]
    def ids(mask):
        return [p for i, p in enumerate(pivots) if mask >> i & 1]
    states = []
    for rank, w in enumerate(words):
        strict = tight = 0
        for i, (r, base, solve) in enumerate(tests):
            c = base if w >> (52+r) & 1 else min(base, 1+solve(FLAGS & ~w))
            if c > 18:
                strict |= 1 << i
            if c == 18:
                tight |= 1 << i
        states.append((rank, strict, tight))
    joint = factorized_solver(bank)
    @lru_cache(maxsize=65536)
    def joint_fails(rank, tight):
        return bool(tight) and joint((words[rank],), tuple(ids(tight)))(FLAGS) > 18
    def fails(row, subset):
        rank, strict, tight = row
        return bool(strict & subset) or joint_fails(rank, tight & subset)

    states.sort(key=lambda row: (row[1].bit_count(), row[2].bit_count(), row[0]))
    blocks, witnesses = [], []
    full = (1 << len(tests)) - 1
    for budget in range(len(pivots)+1):
        while (trial := hitting_set(blocks, budget)) is not None:
            row = next((s for s in states if not fails(s, trial)), None)
            if row is None:
                # Look for a short independent lower-bound certificate.
                # Pairwise disjoint complements require one different pivot each.
                def packing(start, chosen, used):
                    if len(chosen) == budget:
                        return chosen
                    for i in range(start, len(blocks)):
                        if len(blocks)-i < budget-len(chosen):
                            break
                        if not used & blocks[i]:
                            result = packing(i+1, chosen+[i], used | blocks[i])
                            if result is not None:
                                return result
                    return None
                selected = packing(0, [], 0)
                if selected is not None:
                    witnesses = [witnesses[i] for i in selected]
                return dict(path=[9,81], limit=18, relevant=pivots, minimum=ids(trial),
                            outcomes=len(words), witnesses=witnesses)
            # Extend this failing suite while retaining the same surviving word.
            expanded = trial
            for i in range(len(pivots)):
                enlarged = expanded | (1 << i)
                if not fails(row, enlarged):
                    expanded = enlarged
            assert expanded != full and not fails(row, expanded)
            blocks.append(full ^ expanded)
            witnesses.append(dict(rank=row[0], subset=ids(expanded)))
    raise ValueError('Full screen leaves a survivor')


def audit(cert):
    bank = root()
    words = children(bank)
    assert cert['path'] == [9,81] and cert['limit'] == 18 and cert['outcomes']==len(words)
    pivots = [r for r in range(468) if direct_cover(bank,[r])(FLAGS) >= 18]
    assert pivots == cert['relevant']
    suite = cert['minimum']
    assert sorted(set(suite)) == suite and set(suite) <= set(pivots)
    _, menu, counts, remaining, _ = subset_menu(bank,suite,18)
    assert not remaining
    blocks = []
    for item in cert['witnesses']:
        rank, subset = item['rank'], item['subset']
        assert 0 <= rank < len(words) and sorted(set(subset)) == subset and set(subset) <= set(pivots)
        cols = (*bank, words[rank])
        costs = {r:direct_cover(cols,[r])(FLAGS) for r in subset}
        assert all(c <= 18 for c in costs.values())
        tight = [r for r,c in costs.items() if c == 18]
        assert not tight or direct_cover(cols,tight)(FLAGS) <= 18
        blocks.append(sum(1 << i for i,r in enumerate(pivots) if r not in subset))
    assert hitting_set(blocks, len(suite)-1) is None
    return dict(path=cert['path'], minimum_size=len(suite), negative_indices=suite,
                relevant=len(pivots), witnesses=len(blocks), projected_outputs=len(menu),
                rejected=dict(counts))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit',type=Path)
    path = parser.parse_args().audit
    print(json.dumps(audit(json.loads(path.read_bytes())) if path else optimize(),separators=(',',':')))
