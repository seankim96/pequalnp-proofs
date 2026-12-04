"""Validate pivot weight certificates directly on the transposed truth rows."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
import json
from pathlib import Path
import signal

from order3_case35_first_or_batch import timeout_handler
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_rank3_third_or import unions


def check(record):
    path = record['path']
    bank = tuple(parent_pool())
    base = (*bank, bank[28] | bank[34])
    second = unions(set(base) | {word & bank[32] for word in base})[path[0]]
    bank = (*base, second)
    for rank in path[1:]:
        bank = (*bank, unions(canonical_terms(bank)[1])[rank])
    rows = [transpose(bank, i) for i in range(520)]
    k = 19 - len(path)
    assert k == record['k']
    anchors = tuple(sorted({rows[52+i] for i in record['anchors']}))
    weights = {}
    for idx, weight in record['weights'].items():
        assert weight > 0 and 0 <= int(idx) < 468
        row = rows[52+int(idx)]
        weights[row] = weights.get(row, 0) + weight
    assert weights.keys().isdisjoint(anchors)
    a, b = record['ordinary'], record['exceptional']
    assert sum(weights.values()) == record['mass'] > k*a+b
    pivots = sorted(weights, key=weights.get, reverse=True)
    pairs = [(i,j,rows[i] & rows[j]) for i,j in combinations(range(52),2)]
    graphs = {}
    for p in [*pivots,*anchors]:
        adj = [0]*52
        for i,j,common in pairs:
            if common & ~p == 0:
                adj[i] |= 1<<j
                adj[j] |= 1<<i
        graphs[p] = adj
    nodes = packs = 0

    def packing(group, size):
        nonlocal packs
        if not group:
            return False
        adj = [0]*52
        for p in group:
            adj = [x | y for x,y in zip(adj,graphs[p])]
        verdict, witness = find_pack(adj, size, 12000)
        if verdict == 'UNKNOWN':
            raise TimeoutError
        if verdict == 'NO_PACK':
            return False
        assert verdict == 'FOUND' and len(set(witness)) == len(witness) == size
        for i,j in combinations(witness, 2):
            assert any((rows[i] & rows[j]) & ~p == 0 for p in group)
        packs += 1
        return True

    assert all(packing([p],k) for p in pivots)
    assert all(packing([p],k+1) for p in anchors)
    tail = [0]*(len(pivots)+1)
    for i in reversed(range(len(pivots))):
        tail[i] = tail[i+1] + weights[pivots[i]]

    def visit(i, group, mass, cap, size):
        nonlocal nodes
        nodes += 1
        if nodes > 250000:
            raise TimeoutError
        if mass + tail[i] <= cap:
            return
        if mass > cap:
            assert packing(group,size), 'overweight subset without required packing'
            return
        if group and packing(group,size):
            return
        p = pivots[i]
        visit(i+1, (*group,p), mass+weights[p], cap, size)
        visit(i+1, group, mass, cap, size)

    visit(0, (), 0, a, k+1)
    visit(0, anchors, 0, b, k+2)
    return dict(path=path,verdict='VERIFIED',nodes=nodes,packs=packs)


def bounded(record):
    signal.signal(signal.SIGALRM,timeout_handler)
    signal.alarm(90)
    try:
        return check(record)
    except TimeoutError:
        return dict(path=record['path'],verdict='UNKNOWN')
    finally:
        signal.alarm(0)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('ledger',type=Path)
    args = ap.parse_args()
    records = json.loads(args.ledger.read_bytes())['records']
    with ProcessPoolExecutor(max_workers=4) as pool:
        audited = list(pool.map(bounded,(r for r in records if r['verdict']=='OVERWEIGHT')))
    print(json.dumps(dict(wall_seconds=90,packing_nodes=12000,subset_nodes=250000,workers=4,
                          records=audited),separators=(',',':')))
