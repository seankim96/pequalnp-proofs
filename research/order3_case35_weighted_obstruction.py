"""Discover integer pivot weights and check their bounds on all maximal classes."""
import argparse
import json
import signal
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from threadpoolctl import threadpool_limits

from order3_case35_partition_replay import has_clique, maximal_classes, pivot_graph
from order3_case35_first_or_batch import timeout_handler


def discover(path):
    k, pivots, graph = pivot_graph(path)
    anchors = [n for n in pivots if has_clique(graph([n]), k+1)]
    free = sorted(set(pivots)-set(anchors))
    ordinary = maximal_classes(free, [], k, graph)
    neutral = maximal_classes(free, anchors, k+1, graph)
    # Zero weight on anchors: all of them must be in the exceptional class.
    # Normalize ordinary capacity to at most one; penalize the neutral bound.
    if not free:
        return dict(path=path,verdict='NO_CERTIFICATE')
    rows = [[int(n in group) for n in free]+[0] for group in ordinary]
    rows += [[int(n in group) for n in free]+[-1] for group in neutral]
    solution = linprog([-1]*len(free)+[1], A_ub=rows, b_ub=[1]*len(ordinary)+[0]*len(neutral),
                       bounds=[(0,1)]*len(free)+[(0,None)],method='highs',
                       options={'time_limit':15})
    if not solution.success:
        return dict(path=path,verdict='UNKNOWN',solver_status=solution.status)
    if -solution.fun > k+1e-8:
        for scale in [1,2,3,4,5,6,8,10,12,20,60,120,1000,10000,1000000]:
            weights = {n:int(w) for n,w in zip(free,np.rint(scale*solution.x[:-1])) if w>0}
            def limit(groups):
                return max((sum(weights.get(n,0) for n in group) for group in groups),default=0)
            a,b = limit(ordinary), limit(neutral)
            mass = sum(weights.values())
            if mass > k*a+b:
                return dict(path=path,verdict='OVERWEIGHT',k=k,weights=weights,anchors=anchors,
                            ordinary=a,exceptional=b,mass=mass,classes=[len(ordinary),len(neutral)])
    return dict(path=path,verdict='NO_CERTIFICATE')


def bounded(path):
    signal.signal(signal.SIGALRM,timeout_handler)
    signal.alarm(90)
    try:
        return discover(path)
    except TimeoutError:
        return dict(path=path,verdict='UNKNOWN',reason='90-second wall limit')
    finally:
        signal.alarm(0)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('stage',type=Path)
    ap.add_argument('--count',type=int,required=True)
    args=ap.parse_args()
    jobs=json.loads(args.stage.read_bytes())['jobs']
    paths=[j['path']+[r] for j in jobs if j['verdict']=='COMPLETE' for r in j['survivors']]
    with threadpool_limits(limits=1), ProcessPoolExecutor(max_workers=4) as pool:
        results=list(pool.map(bounded,paths[:args.count]))
    print(json.dumps(dict(wall_seconds=90,lp_seconds=15,workers=4,records=results),separators=(',',':')))
