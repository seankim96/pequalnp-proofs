"""Test and record the near-tight class capacity condition for a fixed OR prefix."""
import argparse
import json
import signal
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import reduce
from itertools import combinations
from operator import or_
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_rank3_third_or import unions


class WallLimit(Exception):
    pass


def expire(_signal, _frame):
    raise WallLimit


def probe(path):
    b = tuple(parent_pool())
    base = (*b, b[28] | b[34])
    seconds = unions(set(base) | {w & b[32] for w in base})
    bank = (*base, seconds[path[0]])
    for rank in path[1:]:
        bank = (*bank, unions(canonical_terms(bank)[1])[rank])
    k = 19 - len(path)
    rows = [transpose(bank, i) for i in range(520)]
    costs = [cover_solver(bank,n)(FLAGS) for n in range(468)]
    eligible = [n for n,c in enumerate(costs) if c >= k]
    adj = {}
    statuses = Counter()
    for n in eligible:
        g = [0]*52
        for i,j in combinations(range(52),2):
            if rows[i] & rows[j] & ~rows[52+n] == 0:
                g[i] |= 1 << j
                g[j] |= 1 << i
        adj[n] = g

    def search(ns, target):
        g = [reduce(or_, col) for col in zip(*(adj[n] for n in ns))]
        status, pack = find_pack(g,target,5000)
        statuses[status] += 1
        if pack:
            assert len(set(pack)) == target
            assert all(any(rows[i] & rows[j] & ~rows[52+n] == 0 for n in ns)
                       for i,j in combinations(pack,2))
        return status,pack

    def witness(ns,target):
        return search(ns,target)[1]

    anchors = {n for n in eligible if costs[n] > k and witness([n], k + 1)}
    near = set(anchors)
    near.update(n for n in eligible if n not in anchors and witness([n],k))
    signal.signal(signal.SIGALRM,expire)
    signal.alarm(60)
    try:
        part = extend_partition(k,near,anchors,search)
        if part['verdict']=='UNKNOWN':
            part = exact_partition(k,near,anchors,search)
    except WallLimit:
        part = dict(verdict='UNKNOWN',reason='wall limit')
    finally:
        signal.alarm(0)
    return dict(path=path,k=k,anchors=sorted(anchors),pack_searches=dict(statuses),partition=part)


def extend_partition(k,near,anchors,search):
    # Try two first-fit orders before the exact fallback.
    neutral = sorted(anchors)
    for reverse in (False,True):
        colors = [neutral[:]]
        missing = sorted(near - anchors, reverse=reverse)
        for v in missing:
            positions=sorted(range(len(colors)),key=lambda i:(i!=0,-len(colors[i]),i))
            for i in positions:
                target=k+2 if i==0 else k+1
                if search([*colors[i],v],target)[0]=='NO_PACK':
                    colors[i].append(v)
                    break
            else:
                if len(colors)==k+1:
                    break
                colors.append([v])
        else:
            if all(not g or search(g,k+2 if i==0 else k+1)[0]=='NO_PACK'
                   for i,g in enumerate(colors)):
                assert sorted(n for g in colors for n in g)==sorted(near)
                return dict(verdict='PARTITION',classes=colors,near=len(near))
    return dict(verdict='UNKNOWN',reason='greedy extension incomplete',near=len(near))


def exact_partition(k,near,anchors,search):
    """Enumerate possible neutral extensions and ordinary classes, then cover."""
    vertices=sorted(near-set(anchors))
    n=len(vertices)
    universe=(1<<n)-1
    checked=0
    # A packing timeout leaves an allowed set in this outer relaxation.
    def candidates(target,fixed):
        allowed=[]
        def visit(group,mask,avail):
            nonlocal checked
            while avail:
                bit=avail & -avail
                avail^=bit
                members=(*group,vertices[bit.bit_length()-1])
                checked+=1
                if checked>150000:
                    raise OverflowError
                if search(members,target)[0]!='FOUND':
                    allowed.append(mask|bit)
                    visit(members,mask|bit,avail)
        visit(tuple(fixed),0,universe)
        return allowed
    nodes=0
    try:
        neutral=candidates(k+2,sorted(anchors))+[0]
        ordinary=candidates(k+1,[])
        choices=[[c for c in ordinary if c>>i&1] for i in range(n)]
        failed=set()
        def cover(mask,left):
            nonlocal nodes
            if mask == 0:
                return ()
            if left == 0 or (mask, left) in failed:
                return None
            nodes+=1
            if nodes > 150000:
                raise OverflowError
            i=min((i for i in range(n) if mask>>i&1),key=lambda i:len(choices[i]))
            best=[]
            for c in sorted({c & mask for c in choices[i]},key=lambda c:(-c.bit_count(),c)):
                if any(c & ~d == 0 for d in best):
                    continue
                best.append(c)
                rest=cover(mask^c,left-1)
                if rest is not None:
                    return (c, *rest)
            failed.add((mask,left))
            return None
        def decode(mask):
            return [v for i,v in enumerate(vertices) if mask>>i&1]
        for c in sorted(neutral,key=lambda c:(-c.bit_count(),c)):
            rest=cover(universe^c,k)
            if rest is None:
                continue
            groups=[sorted(anchors)+decode(c),*map(decode,rest)]
            if all(not g or search(g,k+2 if i==0 else k+1)[0]=='NO_PACK'
                   for i,g in enumerate(groups)):
                assert sorted(n for g in groups for n in g)==sorted(near)
                return dict(verdict='PARTITION',classes=groups,near=len(near),
                            set_nodes=checked,cover_nodes=nodes)
            return dict(verdict='UNKNOWN',reason='unverified partition')
        # A circuit with at most k ORs would give a covering partition.
        return dict(verdict='NO_PARTITION',near=len(near),set_nodes=checked,cover_nodes=nodes)
    except OverflowError:
        return dict(verdict='UNKNOWN',reason='exact partition budget',set_nodes=checked,cover_nodes=nodes)


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('stage',type=Path)
    ap.add_argument('--expand',action='store_true')
    ap.add_argument('--count',type=int,required=True)
    args=ap.parse_args()
    data=json.loads(args.stage.read_bytes())
    paths=([j['path']+[r] for j in data['jobs'] if j['verdict']=='COMPLETE' for r in j['survivors']]
           if args.expand else data['next_paths'])
    paths=paths[:args.count]
    with ProcessPoolExecutor(max_workers=4) as pool:
        records=list(pool.map(probe,paths))
    print(json.dumps(dict(packing_budget=5000,set_budget=150000,cover_budget=150000,
                          partition_seconds=60,workers=4,records=records),separators=(',',':')))
