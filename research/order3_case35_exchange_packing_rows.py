"""Improve a 129-row witness by exchanging negative rows while preserving all pair witnesses."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_colored_trace import witness_graph
from order3_case35_grouped_prefix_frontier import verify
from order3_case35_h19_and_or_and import check_record
from order3_case35_h19_zero_twelve_certificates import BASE, POS, packing, prune_sources


def improve(selection, conflicts, weights):
    """At fixed size, try one incoming row followed by greedy repairs of its conflicts."""
    order = sorted(range(len(weights)), key=lambda r: (-weights[r], r))
    while True:
        best_gain = 0
        for incoming in order:
            if selection >> incoming & 1:
                continue
            evicted = selection & conflicts[incoming]
            if evicted.bit_count() > 3:
                continue
            if not evicted:
                cheapest = next(r for r in reversed(order) if selection >> r & 1)
                evicted = 1 << cheapest
            count = evicted.bit_count()
            loss = sum(weights[r] for r in range(len(weights)) if evicted >> r & 1)
            trial = (selection ^ evicted) | (1 << incoming)
            gain = weights[incoming] - loss
            missing = count - 1
            for row in order:
                if not missing:
                    break
                if not (trial >> row & 1 or conflicts[row] & trial):
                    trial |= 1 << row
                    gain += weights[row]
                    missing -= 1
            if not missing and gain > best_gain:
                best_gain, best = gain, trial
        if not best_gain:
            return selection
        selection = best


def search(item):
    index, record = item
    a, d, old = verify(record)
    pool = prune_sources([*BASE, a, d])
    graph = witness_graph(pool)
    conflicts = [sum(1 << int(s) for s in (graph[r] == 0).nonzero()[0] if s != r)
                 for r in range(468)]
    packs = [packing(tuple(sorted({v & POS for v in pool if not v >> (52+r) & 1
                                   and (v & POS).bit_count() > 1}))) for r in range(468)]
    weights = list(map(len, packs))
    original = sorted((j for j, _ in record[2]['packs']), key=lambda j: (-weights[j], j))
    if len(original) < 129:
        return index, None, None
    selected = improve(sum(1 << j for j in original[:129]), conflicts, weights)
    rows = [r for r in range(468) if selected >> r & 1]
    if len(rows) != 129 or any(conflicts[r] & selected for r in rows):
        raise ValueError('invalid row exchange')
    cert = dict(record[2], packs=[[j, packs[j]] for j in rows])
    try:
        floor = check_record((a, d, cert, None))[-1]
    except ValueError as exc:
        if str(exc) != 'two preloaded columns could still fit nineteen ORs':
            raise
        floor = None
    result = [*record[:2], cert, None, floor] if floor and floor > old else None
    return index, floor, result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger', type=Path)
    parser.add_argument('digest')
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    raw = gzip.decompress(args.ledger.read_bytes())
    if sha256(raw).hexdigest() != args.digest:
        raise ValueError('unexpected input ledger')
    records = map(json.loads, raw.splitlines())
    work = ((i, r) for i, r in enumerate(records, 1) if r[3] is None and r[-1] == 20)
    with ProcessPoolExecutor(max_workers=2) as workers, gzip.open(args.output, 'wt') as out:
        for index, floor, result in workers.map(search, work):
            if result:
                print(json.dumps(result, separators=(',', ':')), file=out)
            print(index, floor, bool(result), flush=True)
