"""Replay paid-OR substitutions on raw rows and optionally exhaust the donor menu."""
import argparse
from functools import reduce
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from operator import and_
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_initial_cover import FLAGS
from order3_case35_star_packings import PREFIX13, POINT7
from order3_case35_rank3_third_or import digest
from order3_prefix_search import test_rows


def unions(cols):
    return sorted({a|b for a,b in combinations_with_replacement(cols,2)})


def read_relative(root, data, key):
    path = root/data[key]
    assert sha256(path.read_bytes()).hexdigest() == data[key+'_sha256']
    return json.loads(path.read_bytes())


def prepare(path):
    data = json.loads(path.read_bytes())
    frontier = read_relative(path.parent,data,'frontier')
    if 'stage' in data:
        stage = read_relative(path.parent,data,'stage')
        assert stage['first_rank'] == frontier['first_rank']
        assert stage['parent_sha256'] == data['frontier_sha256']
        jobs = stage['jobs']
    else:
        pairs = {(p[0],p[1]) for p in frontier['next_paths'] if len(p) >= 2}
        jobs = [dict(path=[r],survivors=[i for s,i in pairs if s == r])
                for r in frontier['remaining_indices']]
    rows = []
    for raw,_ in test_rows():
        ws = [bool(raw & (1<<i)) for i in range(26)]
        for is_and,i,j in (*PREFIX13,*POINT7):
            ws.append(ws[i] and ws[j] if is_and else ws[i] or ws[j])
        rows.append(ws)
    assert len(rows) == 520
    b = tuple(sum(1<<i for i,row in enumerate(rows) if row[c]) for c in range(43))
    def masked_choices(bank):
        return unions(set(bank) | {w&bank[32] for w in bank})
    firsts = masked_choices(b)
    assert digest(firsts) == frontier['first_choices_sha256']
    bank = (*b,firsts[frontier['first_rank']])
    seconds = masked_choices(bank)
    assert digest(seconds) == frontier['second_choices_sha256']
    targets = {}
    for j in jobs:
        if not j.get('survivors'):
            continue
        r, = j['path']
        # Regenerate the complete meet closure from scratch at each root.
        thirds = unions(canonical_terms((*bank,seconds[r]))[1])
        if 'stage' in data:
            assert digest(thirds) == j['choices_sha256']
        targets.update({(r,i):(seconds[r],thirds[i]) for i in j['survivors']})
    closed = sorted(set(range(len(seconds)))-set(frontier['remaining_indices']))
    return data,bank,seconds,targets,closed


def audit(path, exhaustive=False):
    data,bank,seconds,targets,closed = prepare(path)
    checked = set()
    def product(values,fs):
        assert fs and all(type(i) is int and 0 <= i < len(values) for i in fs)
        return all(values[i] for i in fs)
    for witness in data['witnesses']:
        node = tuple(witness['path'])
        assert node not in checked and witness['donor'] in closed
        checked.add(node)
        inputs = (*bank,seconds[witness['donor']])
        assert len(witness['targets']) == 2
        for i in range(520):
            values = [bool(w>>i&1) for w in inputs]
            a = product(values,witness['left'])
            b = product(values,witness['right'])
            values.append(a or b)
            for fs,t in zip(witness['targets'],targets[node],strict=True):
                got = product(values,fs)
                want = bool(t>>i&1)
                assert got >= want if i < 52 else got <= want
    missing = [tuple(v) for v in data['no_donor']]
    assert len(checked)+len(missing) == len(targets) == data['pairs_tested']
    assert set(missing) == targets.keys()-checked
    if exhaustive and missing:
        verify_absence(bank,seconds,closed,{node:targets[node] for node in missing})
    return checked


def verify_absence(bank,seconds,closed,targets):
    # The candidate OR must be safe on the required negatives in *both*
    # operands. Enumerate pairs of safe positive supports, without the
    # residual completion test used to discover witnesses.
    import numpy as np
    initial = canonical_terms(bank)[0]
    full = (1<<520)-1
    requirements = {}
    for pair in targets.values():
        for t in pair:
            if t not in requirements:
                fs = [w for w in bank if not t & FLAGS & ~w]
                requirements[t] = (bool(fs),reduce(and_,fs,full))
    canonical = canonical_terms(bank)[1]
    for ix,r in enumerate(closed):
        d = seconds[r]
        groups = {}
        for v in [d,*canonical,*(w&d for w in canonical)]:
            k = v&FLAGS
            groups[k] = groups.get(k,v)&v
        if ix in (0,len(closed)//2,len(closed)-1):
            expanded = initial | {v&d for v in initial} | {d}
            raw = {}
            for v in expanded:
                k=v&FLAGS
                raw[k]=raw.get(k,v)&v
            assert groups == raw
        bounds = {}
        for t,(nonempty,meet) in requirements.items():
            pos = t&FLAGS
            if not pos & ~d:
                nonempty,meet=True,meet&d
            off=meet & ~t & ~FLAGS
            bounds[t]=(0,0) if nonempty and not off else (pos,off)
        safe = {}
        for s,t in targets.values():
            on=bounds[s][0]|bounds[t][0]
            off=bounds[s][1]|bounds[t][1]
            if off not in safe:
                vals=np.asarray([k for k,w in groups.items() if not w&off],dtype=np.uint64)
                safe[off]=np.bitwise_or.outer(vals,vals).ravel()
            mask=np.uint64(on)
            assert not np.any((safe[off]&mask)==mask)


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('ledger',type=Path)
    ap.add_argument('--exhaustive',action='store_true')
    args=ap.parse_args()
    print(len(audit(args.ledger,args.exhaustive)), 'witnesses replayed')
