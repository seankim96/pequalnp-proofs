"""Audit the 221-negative packing after each possible single binary AND."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import sys

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose

from order3_case35_r376_clause_count import separating_certificates

ROOT = Path(__file__).parent / 'results'


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def matching_cover(edges):
    """Return matching and minimum vertex cover, and verify equal cardinality."""
    adj = defaultdict(list)
    for left, right in edges:
        adj[left].append(right)
    partner = {}

    def augment(left, seen):
        for right in adj[left]:
            if right in seen:
                continue
            seen.add(right)
            if right not in partner or augment(partner[right], seen):
                partner[right] = left
                return True
        return False

    for left in adj:
        augment(left, set())
    stack = list(set(adj) - set(partner.values()))
    left_seen, right_seen = set(stack), set()
    while stack:
        for right in adj[stack.pop()]:
            if right in right_seen:
                continue
            right_seen.add(right)
            if right in partner and partner[right] not in left_seen:
                left_seen.add(partner[right])
                stack.append(partner[right])
    cover = (set(adj) - left_seen) | right_seen
    matching = sorted((v,k) for k,v in partner.items())
    assert len(cover) == len(matching) == len(set(partner.values()))
    assert set(adj).isdisjoint(partner.keys()) and all(e in edges for e in matching)
    assert all(i in cover or j in cover for i,j in edges)
    return matching, sorted(cover)


def analyze(bank, indices):
    pos = [transpose(bank,i) for i in range(52)]
    neg = {i: transpose(bank,i+52) for i in indices}
    lost = defaultdict(set)
    for i,j in combinations(indices,2):
        x,y = neg[i],neg[j]
        witnesses = [p for p in pos if p & ~(x|y) == 0]
        assert witnesses
        common = witnesses[0]
        for p in witnesses[1:]:
            common &= p
        for a in bits(common & x & ~y):
            for b in bits(common & y & ~x):
                if a < b:
                    lost[a,b].add((i,j))
                else:
                    lost[b,a].add((j,i))
    histogram = Counter()
    worst = []
    max_drop = -1
    for a,b in combinations_with_replacement(range(len(bank)),2):
        match, cover = matching_cover(lost[a,b])
        drop = len(match)
        histogram[drop] += 1
        if drop >= max_drop:
            if drop > max_drop:
                worst.clear()
            max_drop = drop
            worst.append(dict(operands=[a,b], matching=match, cover=cover))
    # Re-evaluate extended words directly for every worst-case certificate.
    for rec in worst:
        a,b = rec['operands']
        ext = bank + (bank[a] & bank[b],)
        ps = [transpose(ext,i) for i in range(52)]
        ns = {i:transpose(ext,52+i) for i in indices}
        observed = {tuple(sorted((i,j))) for i,j in combinations(indices,2)
                    if all(p & ~(ns[i]|ns[j]) for p in ps)}
        assert observed == {tuple(sorted(pair)) for pair in lost[a,b]}
    assert [rec['operands'] for rec in worst] == [[19,32]]
    assert all(221 - drop >= 190 for drop in histogram if drop != max_drop)
    ext = bank + (bank[19] & bank[32],)
    selected, clauses = separating_certificates(ext)
    assert len(selected) == len(clauses) == 185
    return dict(histogram=dict(sorted(histogram.items())), worst=worst,
                repacked_negative_indices=selected, separating_clauses=clauses)


def replay():
    audit_root(377,14)
    packed = json.loads((ROOT/'case35-r376-cnf-236.json').read_text())['packed_negative_indices']
    assert len(set(packed)) == len(packed) == 221
    base = tuple(parent_pool())
    base += (base[36]|base[37],base[16]|base[8])
    menu = children(base)
    report = {}
    for rank, (a,b) in [(2511,(13,42)), (2848,(21,42)), (2868,(13,21))]:
        assert menu[rank] == base[a]|base[b]
        report[rank] = analyze(base+(menu[rank],),packed)
    return report


if __name__ == '__main__':
    report = replay()
    out = ROOT/'case35-r377-and-damage-237.json'
    serialized = json.dumps(report, separators=(',', ':'))+'\n'
    if sys.argv[1:] == ['--write']:
        out.write_text(serialized)
    else:
        assert serialized == out.read_text()
    for rank, record in report.items():
        print(rank, record['histogram'], 'maximum loss at', [r['operands'] for r in record['worst']])
