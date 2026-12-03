"""Construct a single prepaid wire that can supply a group of first-OR envelopes."""
import argparse
import gzip
import json
from functools import reduce
from operator import and_
from pathlib import Path

from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS
from order3_case35_first_or_envelopes import canonical_terms, dominates


def build(archive, seed, size):
    reps = [int(s,16) for s in json.loads(gzip.decompress(archive.read_bytes()))]
    all_bits = (1 << 520)-1
    demands = []
    base = list(parent_pool())
    for w in reps:
        pos = w & FLAGS
        carrier = reduce(and_, (v for v in base if v & pos == pos), all_bits)
        demands.append((pos, carrier & ~w & ~FLAGS))
    pos, neg = demands[seed]
    chosen = {seed}
    while len(chosen) < size:
        def priority(i):
            p,n = demands[i]
            return ((p & ~pos).bit_count() + (n & ~neg).bit_count(), i)
        i = min((j for j in range(len(reps)) if j not in chosen),key=priority)
        chosen.add(i)
        pos |= demands[i][0]
        neg |= demands[i][1]
    grant = pos | (all_bits & ~FLAGS & ~neg)
    _, terms = canonical_terms(base + [grant])
    supplied = [i for i,w in enumerate(reps) if any(dominates(v,w) for v in terms)]
    assert chosen <= set(supplied)
    return grant,supplied


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("seed",type=int)
    ap.add_argument("size",type=int)
    ap.add_argument("output",type=Path)
    ap.add_argument("--archive",type=Path,default=Path('research/results/case35-first-or-envelopes-160.json.gz'))
    args=ap.parse_args()
    g,ids=build(args.archive,args.seed,args.size)
    args.output.write_bytes(gzip.compress(json.dumps([hex(g)]).encode(),mtime=0))
    print("supplied indices",len(ids),ids)
