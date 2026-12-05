"""Screen the fourth and fifth ORs below (9,464,2514) with explicit one- or two-pivot packings."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from order3_case35_first5_rank61_replay import children, FLAGS
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_first9_rank464_replay import NODE_LIMIT
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import cover_solver
from order3_case35_rank3_third_or import digest


def choices(stage):
    bank = tuple(parent_pool())
    prefix = ((bank[19] & bank[32]) | bank[31], bank[22] | bank[42],
              bank[12] | bank[13], bank[5] | bank[10])
    assert stage in (4, 5)
    for w in prefix[:stage-1]:
        bank += (w,)
    return bank, children(bank)


def obligations(positive, negative, pivots, packs, tight_size):
    """For each packed pair store the mask of negative rows that cover its old common bits."""
    tests = []
    for rows, flags in zip([[r] for r in pivots] + ([pivots] if len(pivots) == 2 else []), packs, strict=True):
        size = tight_size if len(rows) == 1 and len(pivots) == 2 else tight_size+1
        assert len(flags) == len(set(flags)) == size and all(0 <= i < 52 for i in flags)
        fs = sum(1 << f for f in flags)
        groups = {}
        for i,j in combinations(flags, 2):
            common = positive[i] & positive[j]
            witnesses = sum(1 << (52+r) for r in rows if not common & ~negative[r])
            assert witnesses
            groups.setdefault(witnesses, []).append((1 << i) | (1 << j))
        tests.append((fs, groups))
    return tests


def certifies(tests, word):
    for flags, groups in tests:
        selected = word & flags
        if selected.bit_count() <= 1:
            continue
        for witnesses, pairs in groups.items():
            if not word & witnesses and any(selected & p == p for p in pairs):
                return False
    return True


def generate(stage):
    bank, words = choices(stage)
    return generate_at(bank, words, [9,464,2514,3535][:stage-1])


def generate_at(bank, words, path):
    tight_size = 20-len(path)
    positive = [transpose(bank,i) for i in range(52)]
    negative = [transpose(bank,52+r) for r in range(468)]
    pivots = [r for r in range(468) if cover_solver(bank,r)(FLAGS) >= tight_size]
    graphs = {r: tuple(sum(1 << j for j,q in enumerate(positive)
                           if i != j and not (p & q & ~negative[r]))
                       for i,p in enumerate(positive)) for r in pivots}
    def find(word):
        tight = {}
        for r, base in graphs.items():
            g = base if word >> (52+r) & 1 else tuple(
                adj & ~(word & FLAGS) if word >> i & 1 else adj for i,adj in enumerate(base))
            status, ids = find_pack(g,tight_size+1,NODE_LIMIT)
            work[status] += 1
            if ids:
                return [r], [ids]
            status, ids = find_pack(g,tight_size,NODE_LIMIT)
            work[status] += 1
            if ids:
                tight[r] = (g, ids)
        for r,s in combinations(tight,2):
            g = tuple(a | b for a,b in zip(tight[r][0],tight[s][0]))
            status, ids = find_pack(g,tight_size+1,NODE_LIMIT)
            work[status] += 1
            if ids:
                return [r,s], [tight[r][1],tight[s][1],ids]
    work = Counter()
    certificates = []
    remaining = set(range(len(words)))
    for rank in range(len(words)):
        if rank not in remaining:
            continue
        cert = find(words[rank])
        if cert:
            ns, packs = cert
            tests = obligations(positive, negative, ns, packs, tight_size)
            hits = {k for k in remaining if certifies(tests, words[k])}
            assert rank in hits
            remaining -= hits
            certificates.append(dict(seed=rank, pivots=ns, flags=packs, removed=len(hits)))
    return dict(path=list(path), choices=len(words), sha256=digest(words),
                nodes_per_clique=NODE_LIMIT, calls=dict(work),
                certificates=certificates, uncovered=sorted(remaining))


def audit(d):
    stage = len(d['path'])+1
    assert d['path'] == [9,464,2514,3535][:stage-1]
    bank, words = choices(stage)
    assert d['choices'] == len(words) and d['sha256'] == digest(words)
    positive = [transpose(bank,i) for i in range(52)]
    negative = [transpose(bank,52+r) for r in range(468)]
    remaining = set(range(len(words)))
    for cert in d['certificates']:
        ns = cert['pivots']
        assert 1 <= len(ns) <= 2 and len(set(ns)) == len(ns) and all(0 <= r < 468 for r in ns)
        tests = obligations(positive,negative,ns,cert['flags'],21-stage)
        hits = {k for k in remaining if certifies(tests, words[k])}
        assert cert['seed'] in hits and len(hits) == cert['removed']
        remaining -= hits
    assert sorted(remaining) == d['uncovered']
    return dict(covered=len(words)-len(remaining),uncovered=len(remaining),
                certificates=len(d['certificates']))


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit',type=Path)
    parser.add_argument('--stage',type=int,choices=(4,5),default=5)
    args = parser.parse_args()
    path = args.audit
    print(json.dumps(audit(json.loads(path.read_bytes())) if path else generate(args.stage),separators=(',',':')))
