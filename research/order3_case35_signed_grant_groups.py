"""Search a signed envelope of second grants, or audit the completed grant-1584 ledger."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial, reduce
import gzip
from hashlib import sha256
import json
from operator import and_, or_
from pathlib import Path

from order3_case35_grant1584_exchange import limit_memory, projected
from order3_case35_initial_cover import FLAGS
from order3_case35_second_or_batch import candidates


def signed_hull(values):
    return (reduce(or_, values) & FLAGS) | (reduce(and_, values) & ~FLAGS)


def groups(ranks, words, size):
    remaining = list(ranks)
    while remaining:
        first = remaining.pop(0)
        near = sorted(remaining, key=lambda j: ((words[first] ^ words[j]).bit_count(), j))[:size-1]
        yield [first, *near]
        remaining = [r for r in remaining if r not in near]


def run(members, base, words, seconds, rows):
    word = signed_hull([words[r] for r in members])
    record = projected((members[0], word), base, seconds, rows, 4, True)
    return dict(members=members, word=hex(word), **record)


def audit(path):
    data = json.loads(gzip.decompress(path.read_bytes()))
    parent = Path(data['prior_checkpoint'])
    assert sha256(parent.read_bytes()).hexdigest() == data['prior_sha256']
    before = json.loads(gzip.decompress(parent.read_bytes()))
    base, words, ranks = candidates(parent)
    assert data['parent_archive'] == before['parent_archive']
    assert data['parent_inflated_sha256'] == before['parent_inflated_sha256']
    assert base[-1] == base[13] | base[42] and len(base) == 44
    assert len(words) == 2907 and len(ranks) == 106

    def check_record(rec, count):
        rows = rec['rows']
        assert len(rows) == count and rows == sorted(set(rows))
        assert all(0 <= j < 468 for j in rows)
        if rec['verdict'] == 'EXCLUDED':
            counts = rec['primary']
            assert counts == rec['replay'] and counts[-1] == 0
            assert all(c > 0 for c in counts[:-1])
            assert 0 < len(counts) <= 4 < rec['maximum']
        elif rec['verdict'] == 'OPEN_AT_DEPTH':
            assert len(rec['primary']) == 4 and rec['primary'][-1] > 0
        else:
            assert rec['verdict'] == 'UNKNOWN' and rec['reason'] in ('memory', 'timeout')

    singles = data['singletons']
    assert [r['rank'] for r in singles] == ranks
    for rec in singles:
        check_record(rec, 48)
        assert rec['verdict'] == 'EXCLUDED'
    for batch in data['group_batches']:
        records = batch['records']
        expected = list(groups(ranks, words, batch['size']))[:batch['limit']]
        assert [r['members'] for r in records] == expected
        for rec in records:
            values = [words[r] for r in rec['members']]
            hull = int(rec['word'], 16)
            for row in range(520):
                bits = [(v >> row) & 1 for v in values]
                assert (hull >> row) & 1 == (any(bits) if row < 52 else all(bits))
            check_record(rec, batch['rows'])
    for item in data['projected_envelopes']:
        donor = next(r for r in singles if r['rank'] == item['donor'])
        mask = FLAGS | sum(1 << (52+j) for j in donor['rows'])
        hull = signed_hull([words[r] for r in item['members']])
        assert donor['rank'] in item['members'] and hull & mask == words[donor['rank']] & mask
    assert data['packing']['remaining_second_ranks'] == []
    assert data['remaining_indices'] == [i for i in before['remaining_indices'] if i != 1584]
    print(f'{len(ranks)} second choices excluded, {len(data["remaining_indices"])} first choices remain')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkpoint', type=Path, default=Path('research/results/case35-grant1584-exchange-170.json.gz'))
    parser.add_argument('--audit', type=Path)
    parser.add_argument('--size', type=int, default=8)
    parser.add_argument('--limit', type=int, default=14)
    parser.add_argument('--rows', type=int, default=48)
    parser.add_argument('--seconds', type=int, default=30)
    args = parser.parse_args()
    if args.audit:
        audit(args.audit)
    else:
        base, words, ranks = candidates(args.checkpoint)
        worker = partial(run, base=base, words=words, seconds=args.seconds, rows=args.rows)
        with ProcessPoolExecutor(3, initializer=limit_memory) as pool:
            for record in pool.map(worker, list(groups(ranks, words, args.size))[:args.limit]):
                print(json.dumps(record, separators=(',', ':')), flush=True)
