"""Screen physical first grants using the closed nineteen-OR relaxation."""
from functools import reduce
from operator import and_
from pathlib import Path
from hashlib import sha256
import gzip
import json
import argparse

from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS
from order3_case35_grant_search import maximal
from order3_case35_first_or_envelopes import dominates
from order3_case35_rank3_third_or import unions, digest


def screen(second_frontier):
    p = second_frontier.parent
    fixed = json.loads(second_frontier.read_bytes())
    assert fixed['assignment']=='L-meta-2625' and fixed['first']==[28,34]
    sources = [second_frontier, p/'case35-two-grant-retries-196.json.gz']
    nineteen = json.loads(gzip.decompress(sources[1].read_bytes()))
    assert nineteen['unit']=='L-meta-2625' and nineteen['case']==35
    assert not nineteen['remaining_indices'] and not nineteen['unfinished']
    bank = tuple(parent_pool())
    guard = bank[32]
    donor = bank[28] | bank[34]
    words = unions(set(bank) | {w & guard for w in bank})
    closed_fixed = not fixed['remaining_indices']
    if closed_fixed:
        assert fixed['second_choices']==2515 and not fixed['next_paths']
    meets, transfers, remaining = [], [], []
    for rank,target in enumerate(words):
        factors = [i for i,w in enumerate(bank) if not (target & FLAGS & ~w)]
        if factors and dominates(reduce(and_,(bank[i] for i in factors)), target):
            replacement = reduce(and_,(bank[i] for i in factors))
            meets.append([rank,factors])
        elif closed_fixed and (dominates(donor,target) or dominates(donor & guard,target)):
            masked = not dominates(donor,target)
            replacement = (donor & guard) if masked else donor
            transfers.append([rank,masked])
        else:
            remaining.append(rank)
            continue
        for i in range(520):
            bit, want = replacement>>i & 1,target>>i & 1
            assert (bit>=want if i<52 else bit<=want)
    ranks = {words[i]:i for i in remaining}
    representatives = sorted(ranks[w] for w in maximal(ranks))
    others = set(remaining)-set(representatives)
    conditional = []
    for rank in sorted(others):
        donor_rank = next(i for i in representatives if dominates(words[i],words[rank]))
        for row in range(520):
            new, old = (words[i]>>row & 1 for i in (donor_rank,rank))
            assert (new>=old if row<52 else new<=old)
        conditional.append([rank,donor_rank])
    return dict(representative_indices=representatives,conditional_substitutions=conditional,
                first_choices=len(words),first_sha256=digest(words),fixed_rank=words.index(donor),
                fixed_closed=closed_fixed,base_conjunction_witnesses=meets,
                fixed_substitutions=transfers,remaining_indices=remaining,
                input_sha256={f.name:sha256(f.read_bytes()).hexdigest() for f in sources})


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('second_frontier',type=Path)
    args=ap.parse_args()
    print(json.dumps(screen(args.second_frontier),separators=(',',':')))
