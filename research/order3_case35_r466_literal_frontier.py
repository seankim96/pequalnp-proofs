"""Exact clause-count versus total literal count for a fixed 46-wire bank."""
import argparse
from functools import lru_cache, reduce
from itertools import product
import json
from operator import or_
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose
from order3_case35_r464_prime_census import bits, component_primes, components


def rejection_sets(bank, pos, neg):
    """Every useful clause can shrink to a prime rejecting its original pivot."""
    representatives = {}
    all_primes = set()
    for n in neg:
        edges = {p & ~n for p in pos}
        assert 0 not in edges
        minimal = {e for e in edges if not any(s != e and (s & e) == s for s in edges)}
        factors = [component_primes(c) for c in components(minimal)]
        all_primes.update(reduce(or_, parts) for parts in product(*factors))
    for c in sorted(all_primes, key=lambda v: (v.bit_count(), v)):
        accepts = reduce(or_, (bank[k.bit_length()-1] for k in bits(c)))
        assert accepts & ((1 << 52)-1) == (1 << 52)-1
        rejected = ((1 << 468)-1) & ~(accepts >> 52)
        assert rejected
        representatives.setdefault(rejected, c)
    return representatives, len(all_primes)


def pareto(plans):
    best = {}
    threshold = float('inf')
    for count, (weight, witness) in sorted(plans.items()):
        if weight < threshold:
            best[count] = weight, witness
            threshold = weight
    return best


def offer(plans, count, weight, witness):
    if count not in plans or weight < plans[count][0]:
        plans[count] = weight, witness


def covers(reps):
    # Replacing a dominated clause can only improve both objectives.
    kept = []
    for s in sorted(reps, key=lambda v: (reps[v].bit_count(), -v.bit_count(), v)):
        if all(s & z != s for z in kept):
            kept.append(s)
    options = [[s for s in kept if s >> i & 1] for i in range(468)]
    if not all(options):
        return {}, len(kept)
    order = sorted(range(468), key=lambda i: len(options[i]))

    @lru_cache(maxsize=None)
    def solve(remaining):
        if not remaining:
            return {0: (0, ())}
        i = next(i for i in order if remaining >> i & 1)
        plans = {}
        for s in options[i]:
            c = reps[s]
            for count, (weight, witness) in solve(remaining & ~s).items():
                offer(plans, count+1, weight+c.bit_count(), (c, *witness))
        return pareto(plans)

    combined = {0: (0, ())}
    for group in sorted(components(kept)):
        local = solve(reduce(or_, group))
        plans = {}
        for a, (w, wa) in combined.items():
            for b, (v, wb) in local.items():
                offer(plans, a+b, w+v, wa+wb)
        combined = pareto(plans)
    return combined, len(kept)


def replay():
    audit_root(466, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[0] | bank[22],)
    grant = children(bank)[2507]
    assert grant == bank[13] | bank[42]
    bank += (grant,)
    pos = [transpose(bank, i) for i in range(52)]
    neg = [transpose(bank, i+52) for i in range(468)]

    def fs(w):
        return '{' + ', '.join(str(b.bit_length()-1) for b in bits(w)) + '}'

    name = 'PlaneCase35R466PivotWidth'
    root = Path(__file__).resolve().parents[1]
    stmt = (root/'research/statements'/f'{name}.txt').read_text().strip()
    assert stmt in (root/'lean/PEqualNP/Research'/f'{name}.lean').read_text()
    assert 'pos : List (Finset ℕ) := ['+', '.join(map(fs,pos))+']' in stmt
    assert 'neg : Finset ℕ := '+fs(neg[41])+'\n' in stmt
    reps, prime_count = rejection_sets(bank, pos, neg)
    by_width = {}
    for width in [16, 17, 18, 19, 20, len(bank)]:
        allowed = {r: c for r, c in reps.items() if c.bit_count() <= width}
        plans, kept = covers(allowed)
        for count, (weight, witness) in plans.items():
            assert len(set(witness)) == len(witness) == count
            assert sum(c.bit_count() for c in witness) == weight
            assert all(c.bit_count() <= width for c in witness)
            assert all(all(c & p for p in pos) for c in witness)
            assert all(any(c & n == 0 for c in witness) for n in neg)
        by_width[width] = dict(nondominated_sets=kept, plans=plans)
    return dict(primes=prime_count, rejection_sets=len(reps), by_width=by_width)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    result = replay()
    path = Path(__file__).with_name('results') / 'case35-r466-literal-frontier-242.json'
    payload = json.dumps(result, separators=(',', ':')) + '\n'
    if ap.parse_args().write:
        path.write_text(payload)
    else:
        assert path.read_text() == payload
    for width, case in result['by_width'].items():
        print(width, [(c,w) for c,(w,_) in case['plans'].items()])
