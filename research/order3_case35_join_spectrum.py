"""Exact attainable (cardinality, width) pairs before and after dominated-row folds."""
import argparse
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from pathlib import Path

from order3_case35_dominated_rows import graph, discover, eligible


def components(ids, neighbors):
    remaining = set(ids)
    groups = []
    while remaining:
        stack = [min(remaining)]
        remaining.remove(stack[0])
        group = []
        while stack:
            u = stack.pop()
            group.append(u)
            conflicts = [v for v in remaining if not (neighbors[u] >> v & 1)]
            remaining.difference_update(conflicts)
            stack.extend(conflicts)
        groups.append(sorted(group))
    return groups


def local_solver(group, weights, neighbors):
    conflicts = [sum(1 << j for j,v in enumerate(group) if v != u and not neighbors[u] >> v & 1)
                 for u in group]

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return (1,)
        i = (mask & -mask).bit_length()-1
        rest = mask ^ (1 << i)
        table = list(solve(rest))
        for k, bits in enumerate(solve(rest & ~conflicts[i]), 1):
            if k == len(table):
                table.append(0)
            table[k] |= bits << weights[group[i]]
        return tuple(table)

    def witness(k, z):
        mask = (1 << len(group))-1
        picked = []
        while mask:
            i = (mask & -mask).bit_length()-1
            mask ^= 1 << i
            skip = solve(mask)
            if k < len(skip) and (skip[k] >> z) & 1:
                continue
            u = group[i]
            picked.append(u)
            k -= 1
            z -= weights[u]
            mask &= ~conflicts[i]
        if k or z:
            raise ValueError('local witness mismatch')
        return picked

    return solve((1 << len(group))-1), witness


def values(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits ^= bit


def spectrum(ids, weights, neighbors):
    stages = [(1,)]
    local = []
    for group in components(ids, neighbors):
        part, witness = local_solver(group, weights, neighbors)
        old = stages[-1]
        out = [0]*(len(old)+len(part)-1)
        for j, mask in enumerate(part):
            for z in values(mask):
                for k, bits in enumerate(old):
                    out[k+j] |= bits << z
        local.append((group,part))
        stages.append(tuple(out))
        del witness

    def trace(k,z):
        rows = []
        for (group, part), old in zip(reversed(local), reversed(stages[:-1])):
            j,v = next((j,v) for j,mask in enumerate(part) if 0 <= k-j < len(old)
                       for v in values(mask) if v<=z and old[k-j] >> (z-v) & 1)
            if j:
                _, pick = local_solver(group,weights,neighbors)
                rows.extend(pick(j,v))
            k -= j
            z -= v
        return sorted(rows)

    return stages[-1], trace


def analyze(record):
    _, weights, neighbors = graph(record)
    live = (1<<len(weights))-1
    steps = discover(weights,neighbors)
    for u,v in steps:
        if not eligible(u,v,live,weights,neighbors):
            raise ValueError('fold failed replay')
        live ^= 1<<u
    old, trace = spectrum(range(len(weights)),weights,neighbors)
    new, _ = spectrum(list(values(live)),weights,neighbors)
    if len(old)!=len(new) or any(b & ~a or a.bit_length()!=b.bit_length() for a,b in zip(old,new)):
        raise ValueError('fold violated an inclusion or a cardinality optimum')
    lost = [a & ~b for a,b in zip(old,new)]
    example = None
    for k in range(len(lost)-1,-1,-1):
        if lost[k]:
            z = lost[k].bit_length()-1
            rows = trace(k,z)
            if (len(rows)!=k or len(set(rows))!=k or sum(weights[u] for u in rows)!=z or
                    any(not neighbors[u]>>v&1 for i,u in enumerate(rows) for v in rows[:i])):
                raise ValueError('counterexample witness failed')
            example = [k,z,rows]
            break
    print('folds / capacity / original pairs / reduced pairs / lost / largest-size loss',
          len(steps),len(old)-1,sum(a.bit_count() for a in old),sum(b.bit_count() for b in new),
          sum(a.bit_count() for a in lost),example[:2] if example else None,flush=True)
    return dict(preloads=record[:2], folds=steps, original=list(map(hex,old)), reduced=list(map(hex,new)),
                lost_example=example)


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('ledger',type=Path)
    ap.add_argument('digest')
    ap.add_argument('archive',type=Path)
    ap.add_argument('--replay',action='store_true')
    args=ap.parse_args()
    raw=gzip.decompress(args.ledger.read_bytes())
    if sha256(raw).hexdigest()!=args.digest:
        raise ValueError('wrong ledger digest')
    entries=list(map(json.loads,raw.splitlines()))
    indices=[i for i,r in enumerate(entries) if r[-1]==21]
    indices.append(min((i for i,r in enumerate(entries) if r[-1]==20),key=lambda i:len(entries[i][2]['packs'])))
    data=[[i+1,analyze(entries[i])] for i in indices]
    if args.replay:
        if data!=json.loads(gzip.decompress(args.archive.read_bytes())):
            raise ValueError('archive mismatch')
    else:
        args.archive.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
