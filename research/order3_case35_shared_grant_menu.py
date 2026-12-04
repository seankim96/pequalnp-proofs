"""Shared-wire tests and strictly earlier first-OR transfers for Case 35."""
from collections import Counter
from functools import lru_cache, reduce
from hashlib import sha256
import argparse
import json
from operator import and_
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms, dominates
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS
from order3_case35_rank3_third_or import digest, unions

ALL = (1 << 520) - 1


@lru_cache(maxsize=None)
def bounds(bank, word):
    on = word & FLAGS
    eligible = [v for v in bank if not on & ~v]
    return bool(eligible), reduce(and_, eligible, ALL)


def required(bank, word, extra=None):
    eligible, meet = bounds(bank,word)
    on = word & FLAGS
    if extra is not None and not on & ~extra:
        meet &= extra
        eligible = True
    off = meet & ~word & ~FLAGS
    return (0,0) if eligible and off == 0 else (on,off)


class Menu:
    def __init__(self, words):
        self.size = len(words)
        self.words = words
        self.full = (1<<len(words))-1
        self.rows = [sum(1<<i for i,w in enumerate(words) if w>>r&1) for r in range(520)]

    @lru_cache(maxsize=100000)
    def allowed(self, on, off):
        possible = self.full
        for mask,positive in ((on,True),(off,False)):
            while mask and possible:
                bit = mask & -mask
                col = self.rows[bit.bit_length()-1]
                possible &= col if positive else ~col
                mask ^= bit
        return possible


@lru_cache(maxsize=200000)
def verify_factor(bank, target):
    """Reconstruct the actual nonempty conjunction on all 520 rows."""
    fs = [v for v in bank if (target & FLAGS) & ~v == 0]
    assert fs and dominates(reduce(and_,fs),target)


def census(parent, only=None):
    meta = json.loads(parent.read_bytes())
    assert meta['fixed_closed'] and meta['fixed_rank'] == 556
    b = tuple(parent_pool())
    def choices(bank):
        return unions(set(bank) | {w & b[32] for w in bank})
    firsts = choices(b)
    assert digest(firsts) == meta['first_sha256']
    fixed = (*b,firsts[556])
    one = Menu(unions(canonical_terms(b)[1]))
    two = Menu(choices(fixed))
    reps = meta['representative_indices']
    ordered = Menu([firsts[i] for i in reps])
    results = []
    for ix,rank in enumerate(reps):
        if only is not None and only!=rank:
            continue
        first = firsts[rank]
        available = [menu.allowed(*required(base,first)) for base,menu in ((b,one),(fixed,two))]
        counts = Counter()
        records = sha256()
        pending = []
        for i,word in enumerate(choices((*b,first))):
            witness = 0
            for kind,base,menu,initial in zip(('single','fixed'),(b,fixed),(one,two),available):
                possible = initial & menu.allowed(*required(base,word))
                if possible:
                    witness = (possible & -possible).bit_length()-1
                    donor = (*base,menu.words[witness])
                    verify_factor(donor,first)
                    verify_factor(donor,word)
                    break
            else:
                earlier = ordered.allowed(*required(b,word,first)) & ((1<<ix)-1)
                if earlier:
                    kind = 'earlier'
                    idx = (earlier & -earlier).bit_length()-1
                    witness = reps[idx]
                    # The source first grant is independently realizable as the
                    # second under this earlier first. The remaining suffix
                    # can construct word by a nonempty conjunction for free.
                    verify_factor((*b,first,ordered.words[idx]),word)
                else:
                    kind = 'open'
                    pending.append(i)
            counts[kind] += 1
            records.update(f'{i} {kind} {witness}\n'.encode())
        results.append(dict(first=rank,counts=dict(counts),witness_sha256=records.hexdigest()))
        if only is not None:
            results[-1]['open_indices'] = pending
    return dict(parent=parent.name,parent_sha256=sha256(parent.read_bytes()).hexdigest(),
                one_grants=one.size,closed_second_grants=two.size,rows=results)


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('parent',type=Path)
    parser.add_argument('--first',type=int)
    args=parser.parse_args()
    print(json.dumps(census(args.parent,args.first),separators=(',',':')))
