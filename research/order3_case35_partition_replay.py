"""Independently replay the neutral/ordinary capacities of recorded root partitions."""
import argparse
import json
import subprocess
from collections import Counter
from functools import partial
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_rank3_third_or import unions


def has_clique(graph, target):
    # Branch on inclusion or exclusion of a highest-degree vertex. A greedy
    # partition into independent sets bounds the number of usable vertices.
    def visit(pool, need):
        if not need:
            return True
        while pool.bit_count() >= need:
            active=[i for i in range(52) if pool>>i&1]
            active.sort(key=lambda i:(pool & graph[i]).bit_count(),reverse=True)
            colors=[]
            for i in active:
                for j,cls in enumerate(colors):
                    if not cls & graph[i]:
                        colors[j] |= 1<<i
                        break
                else:
                    colors.append(1<<i)
            if len(colors)<need:
                return False
            v=active[0]
            if visit(pool & graph[v],need-1):
                return True
            pool ^= 1<<v
        return False
    return visit((1<<52)-1,target)


def maximal_classes(members,fixed,limit,graph):
    # Grow a layer only when every one-element deletion is present in the
    # preceding layer. All strict supersets of a forbidden family are forbidden.
    fixed=frozenset(fixed)
    if fixed and has_clique(graph(fixed),limit+1):
        return []
    prev={frozenset()}
    maximal=[]
    while prev:
        nxt=set()
        nonmax=set()
        for group in prev:
            for x in members:
                if group and x<=max(group):
                    continue
                bigger=group | {x}
                subs=[bigger-{v} for v in bigger]
                if not all(sub in prev for sub in subs):
                    continue
                if not has_clique(graph(bigger|fixed),limit+1):
                    nxt.add(bigger)
                    nonmax.update(subs)
        maximal.extend(group|fixed for group in prev-nonmax)
        prev=nxt
    return maximal


def sat_cover(vertices,anchors,k,graph,solver):
    possible=sorted(set(vertices)-set(anchors))
    ordinary=maximal_classes(possible,[],k,graph)
    neutral=maximal_classes(possible,anchors,k+1,graph)
    families=ordinary+neutral
    clauses=[[i for i,f in enumerate(families,1) if v in f] for v in vertices]
    bound=len(families)
    # At most k chosen ordinary classes and at most one neutral class. These
    # are forward unary counters. A cover can be made disjoint by deleting
    # duplicate members; every packing upper bound is hereditary.
    def cap(lits,limit):
        nonlocal bound
        last=[]
        for lit in lits:
            current=list(range(bound+1,bound+min(len(last)+1,limit+1)+1))
            bound+=len(current)
            clauses.append([-lit,current[0]])
            for j,c in enumerate(last):
                clauses.append([-c,current[j]])
                if j+1<len(current):
                    clauses.append([-lit,-c,current[j+1]])
            if len(current)>limit:
                clauses.append([-current[-1]])
            last=current
    cap(range(1,len(ordinary)+1),k)
    cap(range(len(ordinary)+1,len(families)+1),1)
    cnf='p cnf %d %d\n'%(bound,len(clauses))+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
    try:
        run=subprocess.run([solver,'-q'],input=cnf,text=True,capture_output=True,timeout=45)
    except subprocess.TimeoutExpired:
        return 'UNKNOWN'
    if run.returncode == 20 and 's UNSATISFIABLE' in run.stdout:
        return 'UNSAT'
    if run.returncode == 10 and 's SATISFIABLE' in run.stdout:
        return 'SAT'
    raise ValueError(('unexpected solver result',run.returncode,run.stdout[-200:]))


def pivot_graph(path):
    root,*rest=path
    bank=tuple(parent_pool())
    base=(*bank,bank[28]|bank[34])
    grant=unions(set(base)|{w & bank[32] for w in base})[root]
    bank=(*base,grant)
    for rank in rest:
        bank=(*bank,unions(canonical_terms(bank)[1])[rank])
    k=18-len(rest)
    # For positives i,j, intersect all their common wires' negative truth
    # columns. A set bit indicates that this negative witnesses incompatibility.
    pair_masks={}
    for i,j in combinations(range(52),2):
        mask=(1<<468)-1
        for w in bank:
            if w>>i&1 and w>>j&1:
                mask &= w>>52
        pair_masks[i,j]=mask
    def graph(ns):
        chosen=sum(1<<n for n in ns)
        g=[0]*52
        for (i,j),mask in pair_masks.items():
            if chosen & mask:
                g[i] |= 1<<j
                g[j] |= 1<<i
        return g
    eligible=[n for n in range(468) if cover_solver(bank,n)(FLAGS)>=k and has_clique(graph([n]),k)]
    return k, eligible, graph


def replay(record,solver=None):
    k, eligible, graph = pivot_graph(record['path'])
    assert k == record['k']
    if record['partition']['verdict']=='NO_PARTITION':
        anchors=[n for n in eligible if has_clique(graph([n]),k+1)]
        verdict=sat_cover(eligible,anchors,k,graph,solver)
        assert verdict in ('UNSAT','UNKNOWN')
        return record['path'],verdict,len(eligible),0
    if record['partition']['verdict']=='UNKNOWN':
        return record['path'],'UNKNOWN',len(eligible),0
    if solver and record['path']==[1631,2519]:
        # Positive control with a known partition for the identical CNF encoding.
        anchors=[n for n in eligible if has_clique(graph([n]),k+1)]
        assert sat_cover(eligible,anchors,k,graph,solver)=='SAT'
    groups=record['partition']['classes']
    assert record['partition']['verdict']=='PARTITION' and len(groups)<=k+1
    assert sorted(n for group in groups for n in group)==eligible
    for idx,group in enumerate(groups):
        assert not has_clique(graph(group),k+2 if idx==0 else k+1)
    return record['path'],'PARTITION',len(eligible),len(groups)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('ledger',type=Path)
    ap.add_argument('--solver',help='pinned CaDiCaL path for NO_PARTITION records')
    ap.add_argument('--root',type=int)
    ap.add_argument('--write',type=Path)
    args=ap.parse_args()
    records=json.loads(args.ledger.read_bytes())['records']
    if args.root is not None:
        records=[r for r in records if r['path'][0]==args.root]
    with ProcessPoolExecutor(max_workers=4) as pool:
        counts=list(pool.map(partial(replay,solver=args.solver),records))
    if args.write:
        args.write.write_text(json.dumps(counts,separators=(',',':'))+'\n')
    print(dict(Counter(v for _,v,_,_ in counts)),sum(a for _,_,a,_ in counts),'pivot occurrences',
          sum(b for _,_,_,b in counts),'classes')
