"""Prioritize wide negative rows on degree ties, then replay a strongest prefix of that ordering."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_colored_trace import witness_graph
from order3_case35_h19_and_or_and import check_record
from order3_case35_h19_zero_twelve_certificates import BASE, POS, independent, packing, prune_sources


def strengthen(item):
    line, record = item
    a, d = (int(x,16) for x in record[:2])
    pool = prune_sources([*BASE,a,d])
    graph = witness_graph(pool)
    packs = []
    for j in range(468):
        masks = {w & POS for w in pool if not (w >> (52+j)) & 1 and (w & POS).bit_count() > 1}
        packs.append(packing(tuple(sorted(masks))))
    width = lambda j: len(packs[j])
    trials = []
    for sign in (1, -1):
        order = sorted(range(468), key=lambda j: (-width(j),sign*j))
        rows = sorted(independent(graph,order),key=lambda j: (-width(j),sign*j))
        if len(rows) < 129:
            continue
        for k in dict.fromkeys((129,(129+len(rows))//2,len(rows))):
            cert = dict(record[2], packs=[[j,packs[j]] for j in rows[:k]])
            try:
                floor = check_record((a,d,cert,None))[-1]
            except ValueError as err:
                if str(err) != 'two preloaded columns could still fit nineteen ORs':
                    raise
                floor = None
            trials.append([sign,k,floor])
            if floor is not None and floor > record[-1]:
                return line,trials,[*record[:2],cert,None,floor]
    return line,trials,None


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('ledger', type=Path)
    p.add_argument('digest')
    p.add_argument('output', type=Path)
    args = p.parse_args()
    raw = gzip.decompress(args.ledger.read_bytes())
    if sha256(raw).hexdigest() != args.digest:
        raise ValueError('input ledger digest changed')
    records = list(map(json.loads,raw.splitlines()))
    with ProcessPoolExecutor(max_workers=2) as workers, gzip.open(args.output,'wt') as out:
        for i,trials,result in workers.map(strengthen,((i,r) for i,r in enumerate(records,1)
                                                      if r[3] is None and r[-1]==20)):
            if result:
                print(json.dumps(result,separators=(',',':')),file=out)
            print(i,trials,bool(result),flush=True)
