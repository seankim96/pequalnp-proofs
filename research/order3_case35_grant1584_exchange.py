"""Exchange an independent OR with an excluded first grant, then screen residual projections."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
from functools import partial
from hashlib import sha256
import gzip
from io import StringIO
import json
from pathlib import Path
import resource
import signal

from order3_case35_first_or_batch import replay, timeout_handler
from order3_case35_grant_search import screen
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_second_or_batch import candidates


def exchanges(base, wires, ranks, data):
    archive = json.loads(gzip.decompress(Path(data['parent_archive']).read_bytes()))
    unresolved = set(data['remaining_indices'])
    donors = {int(word, 16): i for i, word in enumerate(archive)
              if i not in unresolved}
    assert base[-1] == base[13] | base[42]
    result = {}
    for rank in ranks:
        if wires[rank] in donors:
            donor = donors[wires[rank]]
            # Compare each boundary input in the two 45-wire presentations.
            for row in range(520):
                prefix = [(w >> row) & 1 for w in base[:-1]]
                original = [(base[-1] >> row) & 1, (wires[rank] >> row) & 1]
                swapped = [(int(archive[donor], 16) >> row) & 1, prefix[13] | prefix[42]]
                assert original == list(reversed(swapped))
            result[rank] = donor
    return result


def projected(item, base, seconds, row_limit, depth, residual):
    rank, wire = item
    bank = (*base, wire)
    order = sorted(range(468), key=lambda r: (-cover_solver(bank,r)(FLAGS),r))
    rows = sorted(order[:row_limit])
    mask = FLAGS | sum(1 << (52+r) for r in rows)
    small = tuple(w & mask for w in bank)
    record = dict(rank=rank, rows=rows, phase='primary', verdict='UNKNOWN')
    signal.signal(signal.SIGALRM, timeout_handler)
    try:
        signal.alarm(seconds)
        log = StringIO()
        with redirect_stdout(log):
            frontier = screen(small, rows, 17, depth, joint=True)
        maximum, *counts = [int(s.split()[-1]) for s in log.getvalue().splitlines()]
        record.update(maximum=maximum, primary=counts)
        if frontier:
            record['verdict'] = 'OPEN_AT_DEPTH'
        else:
            record['phase'] = 'replay'
            signal.alarm(seconds)
            counts2 = replay(small, depth, joint=True, rows=rows, ors=17, residual_rows=residual)
            assert counts2 == counts and counts2[-1] == 0
            record.update(replay=counts2, verdict='EXCLUDED')
    except TimeoutError:
        record['reason'] = 'timeout'
    except MemoryError:
        record['reason'] = 'memory'
    finally:
        signal.alarm(0)
    return record


def projected_transfers(base, wires, ranks, logs):
    """Independently verify each term substitution on every selected boundary input."""
    used = {}
    for rec in logs:
        if rec['verdict'] != 'EXCLUDED' or 'rows' not in rec:
            continue
        assert rec['primary'] == rec['replay'] and rec['replay'][-1] == 0
        donor = rec['rank']
        bank = (*base, wires[donor])
        rows = rec['rows']
        negatives = sum(1 << (52+r) for r in rows)
        for r in ranks:
            if r == donor or r in used:
                continue
            target = wires[r]
            pos = target & FLAGS
            factors = [i for i,w in enumerate(bank) if pos & ~w == 0]
            val = FLAGS | negatives
            for i in factors:
                val &= bank[i]
            if val & negatives & ~target:
                continue
            for row in [*range(52), *(52+k for k in rows)]:
                actual = all((bank[i] >> row) & 1 for i in factors)
                wanted = bool((target >> row) & 1)
                assert (not wanted or actual) if row < 52 else (not actual or wanted)
            used[r] = dict(donor=donor, rows=rows, factors=factors)
    return used


def audit_ledger(path):
    """Rebuild the bookkeeping and signed substitutions from the saved pass outcomes."""
    ledger = json.loads(gzip.decompress(path.read_bytes()))
    parent = Path(ledger['prior_checkpoint'])
    assert sha256(parent.read_bytes()).hexdigest() == ledger['prior_sha256']
    base, wires, prior = candidates(parent)
    previous = json.loads(gzip.decompress(parent.read_bytes()))
    swaps = exchanges(base, wires, prior, previous)
    assert swaps == {int(k): v for k, v in ledger['exchange_donors'].items()}

    proven = set()
    logs = []
    for batch in ledger['batches']:
        records = batch['records']
        assert len(records) == len({r['rank'] for r in records}) == batch['limit']
        for record in records:
            rank = record['rank']
            assert rank in prior
            if 'rows' in record:
                rows = record['rows']
                assert rows == sorted(set(rows)) and all(0 <= r < 468 for r in rows)
                assert len(rows) == batch['negative_row_count']
            else:
                assert batch['negative_row_count'] == 468 and int(record['second_word'], 16) == wires[rank]
            if record['verdict'] == 'EXCLUDED':
                counts = record['primary']
                assert counts == record['replay'] and counts[-1] == 0
                assert 0 < len(counts) <= batch['depth'] < record['maximum']
                proven.add(rank)
            elif record['verdict'] == 'OPEN_AT_DEPTH':
                assert len(record['primary']) == batch['depth'] and record['primary'][-1] > 0
            else:
                assert record['verdict'] == 'UNKNOWN'
        logs.extend(records)

    remaining = set(prior) - swaps.keys() - proven
    transfers = projected_transfers(base, wires, remaining, logs)
    assert transfers == {int(k): v for k, v in ledger['projected_transfers'].items()}
    remaining -= transfers.keys()
    assert sorted(remaining) == ledger['packing']['remaining_second_ranks']
    assert ledger['packing']['second_choices'] == len(wires)
    assert len(swaps) == ledger['distinct_exchanged']
    assert len(proven) == ledger['distinct_direct']
    assert len(proven & swaps.keys()) == ledger['overlap_direct_exchange']
    assert len(transfers) == ledger['distinct_projected_transfer']
    print(f'{len(prior) - len(remaining)} newly excluded, {len(remaining)} remaining')


def limit_memory():
    resource.setrlimit(resource.RLIMIT_AS, (850 * 1024**2, 850 * 1024**2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkpoint', type=Path,
                        default=Path('research/results/case35-grant1584-or-bound-169.json.gz'))
    parser.add_argument('--prior-logs', type=Path, nargs='*', default=[])
    parser.add_argument('--row-count', type=int, default=16, choices=range(1,469), metavar='1..468')
    parser.add_argument('--depth', type=int, default=3, choices=range(1,18))
    parser.add_argument('--seconds', type=int, default=25)
    parser.add_argument('--residual-replay', action='store_true')
    parser.add_argument('--workers', type=int, default=2)
    parser.add_argument('--limit', type=int, default=444)
    parser.add_argument('--exchange-only', action='store_true')
    parser.add_argument('--audit-ledger', type=Path)
    args = parser.parse_args()
    if args.audit_ledger:
        audit_ledger(args.audit_ledger)
        raise SystemExit
    base, wires, ranks = candidates(args.checkpoint)
    data = json.loads(gzip.decompress(args.checkpoint.read_bytes()))
    swapped = exchanges(base, wires, ranks, data)
    if args.exchange_only:
        print(json.dumps(swapped))
    else:
        done = set(swapped)
        logs = []
        for path in args.prior_logs:
            for line in path.read_text().splitlines():
                record = json.loads(line)
                logs.append(record)
                if record['verdict'] == 'EXCLUDED':
                    done.add(record['rank'])
        done.update(projected_transfers(base, wires, set(ranks) - done, logs))
        jobs = [(r, wires[r]) for r in ranks if r not in done][:args.limit]
        worker = partial(projected, base=base, seconds=args.seconds,
                         row_limit=args.row_count, depth=args.depth, residual=args.residual_replay)
        with ProcessPoolExecutor(args.workers, initializer=limit_memory) as pool:
            for rec in pool.map(worker, jobs, chunksize=1):
                print(json.dumps(rec,separators=(',',':')),flush=True)
