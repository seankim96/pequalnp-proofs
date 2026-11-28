"""Replay reusable clique and coloring witnesses for every two-OR receiver in OR(7,9)."""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
import json
from itertools import combinations

import numpy as np

from order3_case35_h19_masked_point_pairs import guard_unions, prefix_sources
from order3_case35_pinned_operand_census import ALL, BASE, GRAPH, ROOT, SIZE, csv_bytes, members
from order3_case35_ten_eleven_mates import clique_ok
from order3_case35_residual_receiver_colors import check


def physical_columns():
    prefix = [*prefix_sources(), BASE[7] | BASE[9]]
    independent = guard_unions(prefix)
    ordinary = set(prefix) | {w & BASE[32] for w in prefix}
    def dependent(x):
        masked = x & BASE[32]
        return {a | b for a in (x, masked) for b in ordinary | {x,masked}}
    dependent_rows = [dependent(x) for x in independent]
    all_columns = sorted(set(independent).union(*dependent_rows))
    indices = {x:i for i,x in enumerate(all_columns)}
    def selection(cols):
        return sum(1 << indices[x] for x in cols)
    return independent, dependent_rows, all_columns, indices, selection


def row_words(values):
    width = (SIZE+7)//8
    data = b"".join(x.to_bytes(width,"little") for x in values)
    arr = np.frombuffer(data,np.uint8).reshape(len(values),width)
    bits = np.unpackbits(arr, axis=1, bitorder='little')[:,:SIZE]
    return [int.from_bytes(w.tobytes(),'little') for w in np.packbits(bits.T,axis=1,bitorder='little')]


def eliminate(layouts, groups):
    """Each bit is one layout. All rows of the discarded class may move independently."""
    size = len(layouts)
    universe = (1<<size)-1
    left,right = (row_words(cols) for cols in zip(*layouts))
    @lru_cache(maxsize=None)
    def cut(u,v):
        return (left[u]^left[v]) & (right[u]^right[v])
    good = 0
    for i,source in enumerate(groups):
        possible = universe ^ good
        for v in members(source):
            choices = 0
            for j,target in enumerate(groups):
                if i==j:
                    continue
                accepted = possible ^ choices
                for u in members(GRAPH[v] & target):
                    accepted &= cut(v,u)
                    if not accepted:
                        break
                choices |= accepted
                if choices==possible:
                    break
            possible = choices
            if not possible:
                break
        good |= possible
        if good==universe:
            break
    return good


def flat_mask(clique, words, universe):
    if not clique_ok(GRAPH,clique):
        raise ValueError("invalid base clique")
    zero = one = universe
    for v in members(clique):
        zero &= universe ^ words[v]
        one &= words[v]
    return zero | one


def run(mode):
    independent, dependent_rows, columns, indices, selection = physical_columns()
    universe = (1 << len(columns)) - 1
    data = b''.join((c >> 52).to_bytes((SIZE+7)//8,'little') for c in columns)
    rows = np.frombuffer(data,np.uint8).reshape(len(columns),-1)
    bits = np.unpackbits(rows,axis=1,bitorder='little')[:,:SIZE]
    words = [int.from_bytes(row.tobytes(),'little') for row in np.packbits(bits.T,axis=1,bitorder='little')]
    catalog = json.loads(gzip.decompress((ROOT/'case35-h19-7-9-critical-cliques-54.json.gz').read_bytes()))
    base_groups = [int(x,16) for x in catalog['universal133']]
    check(GRAPH,1,base_groups)
    if len(base_groups)!=133:
        raise ValueError("wrong universal palette size")
    lower132 = int(catalog['clique132'],16)
    if lower132.bit_count()!=132:
        raise ValueError("invalid pinned lower bound")
    flat132 = flat_mask(lower132,words,universe)
    forced = 0
    for key in catalog['cliques133']:
        clique = int(key,16)
        if clique.bit_count()!=133:
            raise ValueError("wrong clique size")
        forced |= flat_mask(clique,words,universe)
    all_ind = selection(independent)
    # Any two base color classes can share a color once both operands
    # separate every base edge running between these classes.
    merges = set()
    for left, right in combinations(base_groups,2):
        permitted = universe
        for u in members(left):
            for v in members(right & GRAPH[u]):
                permitted &= words[u] ^ words[v]
        if permitted & all_ind:
            merges.add(permitted)

    upper_triangle = all_ind
    counts = Counter()
    out = [["fourth","ind_le132","ind_eq133","dep_le132","dep_eq133"]]
    pending = set()
    fallback = Counter()
    fixed = BASE[15] | BASE[41]
    fixed_rows = None
    undecided = []
    for x,dep in zip(independent,dependent_rows):
        bit = 1 << indices[x]
        high = universe if bit & forced else forced
        low = 0
        for good in merges:
            if bit & good:
                low |= good
        if high & low:
            raise ValueError("inconsistent certificates")
        depmask = selection(dep)
        def classify(mask):
            return [(mask & m).bit_count() for m in (low,high,universe ^ (low|high))]
        # A failed whole-class merge may still allow its vertices to move to
        # distinct target classes. Deduplicate these layouts on negative rows.
        masks = [upper_triangle, depmask]
        if x == fixed:
            masks.extend([all_ind,depmask & ~all_ind])
        for k,mask in enumerate(masks):
            candidates = mask & ~(low | high)
            fallback[k] += candidates.bit_count()
            for j in members(candidates):
                pending.add(tuple(sorted((x >> 52, columns[j] >> 52))))
        row = []
        for mask in masks[:2]:
            h = (mask & high).bit_count()
            row.extend((mask.bit_count()-h,h))
        for i,n in enumerate(row):
            counts[i] += n
        out.append([hex(x),*row])
        upper_triangle ^= bit
        if x == fixed:
            if not bit & flat132:
                raise ValueError("pin does not preserve the universal 132-clique")
            fixed_rows = [classify(all_ind),classify(depmask & ~all_ind)]
    if upper_triangle or fixed_rows is None:
        raise ValueError("incomplete layout traversal")
    pending=sorted(pending)
    flags=eliminate(pending,base_groups) if pending else 0
    if flags.bit_count()!=len(pending):
        raise ValueError("at least one residual layout is still unresolved")
    fixed_rows=[[lo+residual,high] for lo,high,residual in fixed_rows]
    path=ROOT/'case35-h19-7-9-chromatic-threshold-54.csv.gz'
    result=csv_bytes(out)
    if mode=='write':
        path.write_bytes(gzip.compress(result,mtime=0))
    elif gzip.decompress(path.read_bytes())!=result:
        raise ValueError("layout counts changed")
    print("all distinct physical columns",len(columns),"fourth columns",len(independent),
          "force 133 among fourth", (all_ind & forced).bit_count())
    print("independent (<=132, =133)",[counts[i] for i in range(2)],
          "dependent",[counts[i] for i in (2,3)])
    print("single-class vertex reassignment: independent, dependent, unique projections",
          fallback[0],fallback[1],len(pending))
    print("fixed OR(15,41) exact 132, exact 133; independent, extra dependent",fixed_rows)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['write','verify'])
    run(parser.parse_args().mode)
