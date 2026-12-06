"""Exact single-negative width screen for OR candidates at three Case 35 banks."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver


def classify(bank, cap):
    words = children(bank)
    blocked = [0] * len(words)
    hard = []
    for n in range(468):
        old = cover_solver(bank, n)
        width = old(FLAGS)
        if width <= cap:
            continue
        hard.append((n, width))
        for i, w in enumerate(words):
            if w >> (52 + n) & 1 or 1 + old(FLAGS & ~w) > cap:
                blocked[i] |= 1 << n

    simple = {a | b for a, b in combinations(bank, 2)}
    survivors = [i for i, mask in enumerate(blocked) if not mask]
    # Independent fresh-bank computation on every simple OR at every hard row.
    # Rebuild one cover solver per word and row, including unchanged pivots.
    for n, _ in hard:
        for i, w in enumerate(words):
            if w in simple:
                after = cover_solver((*bank, w), n)(FLAGS)
                assert (after > cap) == bool(blocked[i] >> n & 1)

    # Exact minimum pivot core: each distinct nonzero failure mask must be hit.
    obstruction = set(blocked) - {0}
    edges = {m for m in obstruction if not any(s != m and m & s == s for s in obstruction)}
    from order3_case35_r464_prime_census import components, component_primes
    core = 0
    for group in components(edges):
        core |= min(component_primes(group), key=lambda m: (m.bit_count(), m))
    assert all(m & core for m in obstruction)
    return dict(cap=cap, candidates=len(words), hard=hard,
                minimal_core=[n for n, _ in hard if core >> n & 1],
                simple_candidates=sum(w in simple for w in words),
                simple_survivors=[i for i in survivors if words[i] in simple],
                survivors=survivors,
                failures_by_multiplicity=dict(sorted(Counter(m.bit_count() for m in blocked).items())))


def replay():
    audit_root(474, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[11] | bank[22],)
    menu = children(bank)
    assert menu[2511] == bank[13] | bank[42]
    result = {'third': classify(bank, 18)}
    reverse = bank + (menu[3468],)
    assert reverse[-1] == bank[5] | bank[10]
    reverse += (children(reverse)[2579],)
    bank += (menu[2511],)
    result['fourth'] = classify(bank, 17)
    bank += (children(bank)[3539],)
    assert bank[-2:] == tuple(reversed(reverse[-2:]))
    assert children(bank) == children(reverse)
    result['fifth'] = classify(bank, 16)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    result = replay()
    path = Path(__file__).with_name('results') / 'case35-r474-width-screen-245.json'
    payload = json.dumps(result, separators=(',', ':')) + '\n'
    if args.write:
        path.write_text(payload)
    else:
        assert path.read_text() == payload
    for stage, r in result.items():
        print(stage, r['candidates'], len(r['hard']), r['minimal_core'],
              len(r['survivors']), len(r['simple_survivors']))
