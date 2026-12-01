"""Test exact-product preload pools for the remaining floor-20 products of checkpoint 124."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor

from order3_case35_grouped_prefix_frontier import verify
from order3_case35_h19_guard_envelopes import least_preload
from order3_case35_h19_zero_twelve_certificates import BASE, envelope, independent, prune_sources, witness_graph
from order3_case35_weighted_row_order import strengthen

ROOT = Path(__file__).parent / 'results'
STEM = 'case35-h19-10-43-mask0-'


def singleton(product):
    a = envelope(BASE[3] & BASE[15])
    d = envelope(least_preload([product],BASE[32]))
    pool = prune_sources([*BASE,a,d])
    graph = witness_graph(pool)
    off = independent(graph,[j for j in range(468) if not (BASE[32] >> (52+j)) & 1])
    if len(off) < 65:
        return product,[],None
    # 20 is the improvement threshold. Only verify() can admit an output rank.
    return strengthen((product,[hex(a),hex(d),dict(guard=off),None,20]))


if __name__ == '__main__':
    data = gzip.decompress((ROOT/(STEM+'best-donors-124.json.gz')).read_bytes())
    if sha256(data).hexdigest() != '6caa1c4692a7d7235952363fe828e99d64602e2686f5e38b1c8666c1c46b379b':
        raise ValueError('unexpected donor map')
    products = [int(row[0],16) for row in json.loads(data) if row[4]==20]
    records = []
    with ProcessPoolExecutor(max_workers=2) as workers:
        for p,trials,r in workers.map(singleton,products):
            print(hex(p),trials,bool(r),flush=True)
            if r:
                verify(r)
                records.append(json.dumps(r,separators=(',',':'))+'\n')
    (ROOT/(STEM+'singletons-124.jsonl.gz')).write_bytes(gzip.compress(''.join(records).encode(),mtime=0))
