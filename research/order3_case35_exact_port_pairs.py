"""Test missing port edges by exact maximum compatible row search in each constant fiber."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from unittest.mock import patch

import order3_case35_star_preloads as preloads
from order3_case35_colored_trace import witness_graph
from order3_case35_grouped_prefix_frontier import verify
from order3_case35_point_seven_probes import replay
from order3_case35_two_or_preloads import clique


class NodeBudget(Exception):
    pass


def maximum_family(rows, conflicts, limit):
    calls = 0

    @lru_cache(None)
    def solve(mask):
        nonlocal calls
        calls += 1
        if calls > limit:
            raise NodeBudget()
        if not mask:
            return 0
        seed = mask & -mask
        component = seed
        todo = seed
        while todo:
            bit = todo & -todo
            todo ^= bit
            found = conflicts[bit.bit_length()-1] & mask & ~component
            component |= found
            todo |= found
        rest = mask ^ component
        if rest:
            return solve(component) | solve(rest)
        if mask == seed:
            return mask
        ids = [v for v in rows if mask >> v & 1]
        pivot = max(ids, key=lambda v: (conflicts[v] & mask).bit_count())
        other = mask ^ (1 << pivot)
        take = (1 << pivot) | solve(other & ~conflicts[pivot])
        omit = solve(other)
        return take if take.bit_count() >= omit.bit_count() else omit

    try:
        witness = solve(sum(1 << v for v in rows))
        return [v for v in rows if witness >> v & 1], calls
    except NodeBudget:
        return None, calls
    finally:
        solve.cache_clear()


def analyze(record, port_graph, limit):
    with patch.object(preloads, 'replay', wraps=preloads.replay) as observed:
        rank = verify(record)
    pool, cert = observed.call_args.args
    ids = port_graph['ports']
    known = {(u,v) for u,v,_ in cert['incompatible']}
    if known != {(u,v) for j,u in enumerate(ids) for i,v in enumerate(ids) if j<i and port_graph['neighbors'][j] >> i & 1}:
        raise ValueError('port graph mismatch')
    flags = witness_graph(pool)
    conflicts = [sum(1 << j for j in range(len(flags)) if i != j and not flags[i,j]) for i in range(len(flags))]
    extended = list(cert['incompatible'])
    verdicts = {}
    nodes = 0
    for u,v in combinations(ids,2):
        if (u,v) in known:
            continue
        fibers = defaultdict(list)
        for j in range(len(flags)):
            if v >= len(pool) and pool[32] >> (52+j) & 1:
                continue
            key = tuple(pool[a] >> (52+j) & 1 if a < len(pool) else 0 for a in (u,v))
            fibers[key].append(j)
        caps = []
        witness = None
        for group in sorted(fibers.values(), key=len, reverse=True):
            if len(group) < 65:
                caps.append(['size',len(group)])
                continue
            rows, calls = maximum_family(group, conflicts, limit)
            nodes += calls
            if rows is None:
                caps.append(['unknown',calls])
                continue
            clique(flags, rows)
            caps.append(['exact',len(rows)])
            if len(rows) >= 65:
                witness = rows[:65]
                extended.append([u,v,witness])
                break
        state = 'edge' if witness else 'unknown' if any(k=='unknown' for k,_ in caps) else 'no fiber reaches 65'
        verdicts[f'{u},{v}'] = [state,caps,witness]
    new_constants = []
    unary = {}
    guard = cert['guard']
    retired = set()
    for port in ids:
        if port > len(pool):
            continue
        masked = port == len(pool)
        column = pool[32] if masked else pool[port]
        attempts = []
        for value in ([0] if masked else [0, 1]):
            group = [j for j in range(len(flags)) if (column >> (52+j)) & 1 == value]
            if len(group) < 129:
                attempts.append([value,'size',len(group)])
                continue
            rows, calls = maximum_family(group, conflicts, limit)
            nodes += calls
            if rows is None:
                attempts.append([value,'unknown',calls])
                continue
            clique(flags,rows)
            attempts.append([value,'exact',len(rows)])
            if len(rows) >= 129:
                if masked:
                    guard = rows[:129]
                    retired.update([len(pool),len(pool)+1])
                else:
                    new_constants.append([port,rows[:129]])
                    retired.add(port)
                break
        unary[str(port)] = attempts
    extended = [edge for edge in extended if set(edge[:2]).isdisjoint(retired)]
    amended = dict(cert, incompatible=extended, guard=guard, constants=cert['constants']+new_constants)
    checked = replay(pool, amended, unique_paid_outputs=True)
    if checked[-1] < rank[-1]:
        raise ValueError('adding valid edges weakened checked floor')
    print('missing pairs / states / recursion nodes / prior floor / new floor', len(verdicts),
          sorted(Counter(x[0] for x in verdicts.values()).items()), nodes,rank[-1],checked[-1],flush=True)
    return dict(verdicts=verdicts, unary=unary, retired=sorted(retired), new_constants=new_constants,
                guard=guard if len(guard)>len(cert['guard']) else None,
                original_floor=rank[-1], checked=checked, nodes=nodes)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger',type=Path)
    parser.add_argument('digest')
    parser.add_argument('profiles',type=Path)
    parser.add_argument('archive',type=Path)
    parser.add_argument('--nodes',type=int,default=15000)
    parser.add_argument('--replay',action='store_true')
    args=parser.parse_args()
    raw=gzip.decompress(args.ledger.read_bytes())
    if sha256(raw).hexdigest()!=args.digest:
        raise ValueError('ledger changed')
    records=list(map(json.loads,raw.splitlines()))
    profiles=json.loads(gzip.decompress(args.profiles.read_bytes()))
    if len(profiles)!=len(records):
        raise ValueError('profile count changed')
    data={}
    for i in range(len(records)):
        capacity = len(profiles[i]['profile']) - 1
        print('line / maximum simultaneously selectable ports',i+1,capacity,flush=True)
        data[str(i+1)] = analyze(records[i],profiles[i],args.nodes)
    encoded=json.dumps(data,separators=(',',':')).encode()
    if args.replay:
        if encoded!=gzip.decompress(args.archive.read_bytes()):
            raise ValueError('pair archive mismatch')
    else:
        args.archive.write_bytes(gzip.compress(encoded,mtime=0))
