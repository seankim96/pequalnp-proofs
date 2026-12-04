"""Replace a second and a third grant using a closed second bank and one OR."""
from collections import Counter
from functools import lru_cache, reduce
from hashlib import sha256
from operator import and_
from pathlib import Path
import argparse
import json

from order3_case35_first_or_envelopes import canonical_terms, dominates
from order3_case35_grant_search import extend_terms
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS
from order3_case35_rank3_third_or import digest, unions
from order3_case35_shared_grant_menu import required

ALL = (1 << 520) - 1


def inputs(frontier, stage=None):
    parent = json.loads(frontier.read_bytes())
    if stage is None:
        by_root = {}
        for path in parent['next_paths']:
            if len(path) >= 2:
                by_root.setdefault(path[0],set()).add(path[1])
        jobs = [dict(path=[r],survivors=sorted(ts),verdict='COMPLETE') for r,ts in by_root.items()]
    else:
        source = json.loads(stage.read_bytes())
        assert source['parent_sha256'] == sha256(frontier.read_bytes()).hexdigest()
        assert source['first_rank'] == parent['first_rank']
        jobs = source['jobs']
    b = tuple(parent_pool())
    firsts = unions(set(b) | {w & b[32] for w in b})
    assert digest(firsts) == parent['first_choices_sha256']
    bank = (*b, firsts[parent['first_rank']])
    seconds = unions(set(bank) | {w & b[32] for w in bank})
    assert digest(seconds) == parent['second_choices_sha256']
    terms = canonical_terms(bank)[1]
    targets = {}
    for j in jobs:
        if j['verdict'] == 'UNKNOWN':
            continue
        root, = j['path']
        assert root in parent['remaining_indices']
        thirds = unions(extend_terms(terms, seconds[root]))
        if stage is not None:
            assert digest(thirds) == j['choices_sha256']
        for r in j['survivors']:
            targets[root,r] = (seconds[root],thirds[r])
    closed = sorted(set(range(len(seconds))) - set(parent['remaining_indices']))
    return bank, seconds, targets, closed


def factors(bank, on):
    return [i for i,w in enumerate(bank) if not on & ~w]


def meet(bank, indices):
    assert indices
    return reduce(and_, (bank[i] for i in indices))


def complete_operand(lefts, augmented, core, on, off):
    donor = augmented[-1]
    for left in lefts:
        if left & off:
            continue
        residual = on & ~left
        nonempty,right = core(residual)
        if not residual & ~donor:
            right &= donor
            nonempty = True
        if nonempty and not right & off:
            return factors(augmented,left & FLAGS), factors(augmented,residual)
    return None


def census(frontier, stage):
    bank, seconds, targets, closed = inputs(frontier,stage)
    terms = canonical_terms(bank)[1]
    pending = dict(targets)
    proved = []
    stats = Counter()

    @lru_cache(maxsize=65536)
    def core(on):
        fs = factors(bank,on)
        return bool(fs), meet(bank,fs) if fs else ALL

    for r in closed:
        if not pending:
            break
        d = seconds[r]
        augmented = (*bank,d)
        lefts = sorted(extend_terms(terms,d))
        for path,(s,t) in list(pending.items()):
            stats['queries'] += 1
            on1,off1 = required(bank,s,d)
            on2,off2 = required(bank,t,d)
            on,off = on1|on2, off1|off2
            witness = complete_operand(lefts,augmented,core,on,off)
            if witness is None:
                continue
            left_fs,right_fs = witness
            grant = meet(augmented,left_fs) | meet(augmented,right_fs)
            supplied = (*augmented,grant)
            fx = [factors(supplied,w & FLAGS) for w in (s,t)]
            assert all(dominates(meet(supplied,fs),w) for fs,w in zip(fx,(s,t)))
            proved.append(dict(path=path,donor=r,left=left_fs,right=right_fs,targets=fx))
            del pending[path]
    return dict(frontier=frontier.name,frontier_sha256=sha256(frontier.read_bytes()).hexdigest(),
                **(dict(stage=stage.name,stage_sha256=sha256(stage.read_bytes()).hexdigest()) if stage else {}),
                closed_seconds=len(closed),pairs_tested=len(targets),stats=dict(stats),
                witnesses=sorted(proved,key=lambda rec:rec['path']),no_donor=sorted(pending))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('frontier',type=Path)
    ap.add_argument('stage',type=Path,nargs='?')
    args = ap.parse_args()
    print(json.dumps(census(args.frontier,args.stage),separators=(',',':')))
