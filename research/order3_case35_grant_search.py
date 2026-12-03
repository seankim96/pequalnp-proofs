"""Bound the number of additional ORs after a particular first-OR envelope."""
import argparse
import gzip
from itertools import combinations_with_replacement
import json
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms, dominates
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver


def add_term(groups, w):
    key = w & FLAGS
    groups[key] = groups.get(key, w) & w


def extend_terms(terms, wire):
    groups = {}
    for t in terms:
        add_term(groups, t)
        add_term(groups, t & wire)
    add_term(groups, wire)
    return tuple(groups.values())


def maximal(columns):
    kept = []
    # Any signed dominator comes before its dominated column.
    for w in sorted(columns, key=lambda v: (-(v & FLAGS).bit_count(), (v & ~FLAGS).bit_count(), v)):
        if not any(dominates(x,w) for x in kept):
            kept.append(w)
    return kept


def screen(base, rows, ors, depth, *, joint=False):
    mask = FLAGS | sum(1 << (52+r) for r in rows)
    base = [w & mask for w in base]
    _, first_terms = canonical_terms(base)
    solvers = [cover_solver(base,r) for r in rows]
    sizes = [f(FLAGS) for f in solvers]
    print('initial cover maximum', max(sizes), flush=True)
    assert max(sizes) > depth  # every solution must use at least this many ORs
    def choices(path, terms, cap):
        bad = 0
        tests = []
        for row, size, f in zip(rows,sizes,solvers):
            if size <= cap:
                continue
            bit = 1 << (52+row)
            opt = [(0,0)]
            for v in path:
                if not v & bit:
                    opt += [(m | (v & FLAGS), k+1) for m,k in opt]
            current = min(k+f(FLAGS & ~m) for m,k in opt)
            if current > cap+1:
                return []
            if current > cap:
                bad |= bit
                tests.append((f,opt))
        operands = [v for v in terms if not v & bad]
        if joint and len(tests) >= 2:
            from order3_case35_joint_pivots import canonical_cover
            together = canonical_cover(operands)
            if together(FLAGS) > cap + 1:
                return []
            tests.append((together, [(0, 0)]))
        zs = {a|b for a,b in combinations_with_replacement(operands,2)}
        for f,opt in tests:
            zs = {z for z in zs if any(k+f(FLAGS & ~(z|m)) < cap for m,k in opt)}
            if not zs:
                break
        return maximal(zs)
    frontier = {(): first_terms}
    for level in range(1, depth+1):
        new = {}
        for path, terms in frontier.items():
            for w in choices(path,terms,ors+1-level):
                key = tuple(sorted((*path,w)))
                if key not in new:
                    new[key] = extend_terms(terms,w)
        frontier = new
        print('additional ORs / unordered banks',level,len(new),flush=True)
        if not new:
            break
    return frontier


def run(index, depth, archive):
    grant = int(json.loads(gzip.decompress(archive.read_bytes()))[index],16)
    return screen([*parent_pool(),grant], list(range(468)),18,depth)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('index',type=int)
    ap.add_argument('--depth',type=int,default=5)
    ap.add_argument('--archive',type=Path,default=Path('research/results/case35-first-or-envelopes-160.json.gz'))
    args = ap.parse_args()
    run(args.index,args.depth,args.archive)
