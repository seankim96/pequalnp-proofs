"""A sufficient set of third-OR paths with explicit direct meet substitutions."""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_initial_cover import FLAGS
from order3_case35_shared_grant_menu import required
from order3_case35_shared_or_repair import factors, inputs, meet
from order3_case35_first_or_envelopes import dominates


def census(frontier):
    bank,seconds,paths,_=inputs(frontier)
    grouped={}
    for (root,third),(_,word) in paths.items():
        grouped.setdefault(root,[]).append(((root,third),word))
    candidates={node:set() for node in paths}
    for root,items in grouped.items():
        donor=seconds[root]
        @lru_cache(maxsize=None)
        def matching(target):
            on,off=required(bank,target,donor)
            return {node for node,w in items if not (on & ~w or off & w)}
        for node,(a,b) in paths.items():
            candidates[node].update(matching(a) & matching(b))
        matching.cache_clear()
    # Strict dominators are preferable. Equivalent paths use lexical order.
    reps=sorted(r for r,ds in candidates.items() if all(r in candidates[d] and r<=d for d in ds))
    transfers=[]
    for node in sorted(paths):
        assert node in candidates[node]
        if node in reps:
            continue
        d=next(r for r in reps if r in candidates[node])
        bank2=(*bank,*paths[d])
        fs=[factors(bank2,t & FLAGS) for t in paths[node]]
        assert all(dominates(meet(bank2,f),t) for f,t in zip(fs,paths[node]))
        transfers.append(dict(path=node,donor=d,targets=fs))
    return dict(frontier=frontier.name,frontier_sha256=sha256(frontier.read_bytes()).hexdigest(),
                representatives=reps,conditional=transfers)


def audit(path):
    from order3_case35_repair_audit import prepare
    cert,bank,_,targets,_=prepare(path)
    reps=set(map(tuple,cert['representatives']))
    assert reps <= targets.keys() and len(reps)==len(cert['representatives'])
    dependencies={}
    for rec in cert['conditional']:
        node,d=tuple(rec['path']),tuple(rec['donor'])
        assert node in targets and node not in reps and node not in dependencies and d in reps
        available=(*bank,*targets[d])
        for t,fs in zip(targets[node],rec['targets'],strict=True):
            assert fs and all(type(i) is int and 0 <= i < len(available) for i in fs)
            for k in range(520):
                got=all(available[i]>>k&1 for i in fs)
                want=bool(t>>k&1)
                assert got >= want if k < 52 else got <= want
        dependencies[node]=d
    assert reps | dependencies.keys() == targets.keys()
    return dependencies


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('frontier',type=Path)
    print(json.dumps(census(ap.parse_args().frontier),separators=(',',':')))
