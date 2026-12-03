"""Continue the 17-OR screen at surviving second-OR ranks under first grant 1584."""
import argparse
from contextlib import redirect_stdout
from functools import partial
import gzip
from hashlib import sha256
from io import StringIO
from itertools import combinations_with_replacement
import json
from multiprocessing import Pool
from pathlib import Path
import signal

from order3_case35_first_or_batch import replay, timeout_handler
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant_search import maximal, screen
from order3_case35_h19_masked_point_pairs import parent_pool


def candidates(checkpoint):
    data = json.loads(gzip.decompress(checkpoint.read_bytes()))
    raw = gzip.decompress(Path(data['parent_archive']).read_bytes())
    assert sha256(raw).hexdigest() == data['parent_inflated_sha256']
    base = (*parent_pool(), int(json.loads(raw)[1584], 16))
    _, terms = canonical_terms(base)
    wires = maximal({a | b for a, b in combinations_with_replacement(terms, 2)})
    assert len(wires) == data['packing']['second_choices']
    return base, wires, data['packing']['remaining_second_ranks']


def classify(item, base, seconds, depth):
    rank, word = item
    bank = (*base, word)
    record = dict(rank=rank, second_word=hex(word), verdict='UNKNOWN', phase='primary')
    signal.signal(signal.SIGALRM, timeout_handler)
    try:
        signal.alarm(seconds)
        logged = StringIO()
        with redirect_stdout(logged):
            frontier = screen(bank, range(468), 17, depth, joint=True)
        maximum, *counts = [int(s.split()[-1]) for s in logged.getvalue().splitlines()]
        record.update(maximum=maximum, primary=counts)
        if frontier:
            record['verdict'] = 'OPEN_AT_DEPTH'
        else:
            record['phase'] = 'replay'
            signal.alarm(seconds)
            independent = replay(bank, depth, joint=True, factorize=False, ors=17)
            assert counts == independent and counts[-1] == 0
            record.update(verdict='EXCLUDED', replay=independent)
    except TimeoutError:
        pass
    finally:
        signal.alarm(0)
    return record


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--checkpoint', type=Path, default=Path('research/results/case35-grant1584-or-bound-169.json.gz'))
    p.add_argument('--offset', type=int, default=0)
    p.add_argument('--limit', type=int, required=True)
    p.add_argument('--seconds', type=int, required=True)
    p.add_argument('--workers', type=int, default=1)
    p.add_argument('--depth', type=int, default=4, choices=range(1,18))
    args = p.parse_args()
    base, wires, ranks = candidates(args.checkpoint)
    jobs = [(r, wires[r]) for r in ranks[args.offset:args.offset+args.limit]]
    with Pool(args.workers, maxtasksperchild=4) as pool:
        for record in pool.imap_unordered(partial(classify, base=base, seconds=args.seconds,
                                                  depth=args.depth), jobs):
            print(json.dumps(record, separators=(',', ':')), flush=True)
