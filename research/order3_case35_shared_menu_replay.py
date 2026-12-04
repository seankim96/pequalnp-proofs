"""Replay sampled full first-rank ledgers by scanning ordered donors directly."""
import argparse
from collections import Counter
from functools import reduce
from hashlib import sha256
from operator import and_
from pathlib import Path
import json

from order3_case35_first_or_envelopes import canonical_terms, dominates
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS
from order3_case35_rank3_third_or import unions


def direct_test(bank, target):
    factors = [w for w in bank if target & FLAGS & ~w == 0]
    meet = reduce(and_, factors, (1 << 520) - 1)
    base_suffices = factors and dominates(meet, target)

    def accepts(donor):
        return base_suffices or (target & FLAGS & ~donor == 0 and dominates(meet & donor, target))

    return accepts


def replay(path, ranks):
    ledger = json.loads(path.read_bytes())
    parent = path.with_name(ledger['parent'])
    assert sha256(parent.read_bytes()).hexdigest() == ledger['parent_sha256']
    reps = json.loads(parent.read_bytes())['representative_indices']
    bank = tuple(parent_pool())

    def choices(b):
        return unions(set(b) | {w & bank[32] for w in b})

    firsts = choices(bank)
    fixed = (*bank, firsts[556])
    menus = [('single', bank, unions(canonical_terms(bank)[1])), ('fixed', fixed, choices(fixed))]
    for rank in ranks:
        early_ranks = reps[:reps.index(rank)]
        early = [(i, firsts[i]) for i in early_ranks]
        first = firsts[rank]
        viable = [(tag,b,[(i,w) for i,w in enumerate(words) if ok(w)])
                  for tag,b,words in menus for ok in [direct_test(b,first)]]
        records = sha256()
        counts = Counter()
        for ix,second in enumerate(choices((*bank,first))):
            for tag,b,donors in [*viable, ('earlier', (*bank,first), early)]:
                ok = direct_test(b,second)
                witness = next((i for i,w in donors if ok(w)), None)
                if witness is not None:
                    break
            else:
                tag, witness = 'open', 0
            counts[tag] += 1
            records.update(f'{ix} {tag} {witness}\n'.encode())
        row = next(r for r in ledger['rows'] if r['first'] == rank)
        assert counts == row['counts'] and records.hexdigest() == row['witness_sha256']
        print(rank, sum(counts.values()), dict(counts), flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('ledger', type=Path)
    ap.add_argument('ranks', type=int, nargs='+')
    args = ap.parse_args()
    replay(args.ledger,args.ranks)
