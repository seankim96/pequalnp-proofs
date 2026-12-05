"""Encode arbitrary pairs of conjunctions that evade the recorded Case 35 packings."""
import argparse
import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from order3_case35_first9_rank464_packings import choices
from order3_case35_grant1584_packing import transpose


def encode(stage, control=False):
    bank, words = choices(stage)
    tag = {4:'fourth', 5:'fifth'}[stage]
    certificate = Path(__file__).with_name('results') / f'case35-first9-{tag}-packs-214.json'
    packs = json.loads(certificate.read_bytes())['certificates']
    if control and stage != 4:
        raise ValueError('the positive control is the surviving fourth OR')
    targets = [words[3535]] if stage == 4 else []
    return evasion_cnf(bank, packs, [] if control else targets, words[3535] if control else None)


def evasion_cnf(bank, packs, targets, fixed=None):
    rows = [transpose(bank,i) for i in range(520)]
    clauses = []
    last = 2*len(bank)
    def conjunction(lits):
        nonlocal last
        if len(lits) == 1:
            return lits[0]
        last += 1
        out = last
        clauses.extend([[-out,x] for x in lits])
        clauses.append([out,*(-x for x in lits)])
        return out
    def disjunction(lits):
        return -conjunction([-x for x in lits])
    for offset in (0,len(bank)):
        clauses.append([offset+1+j for j in range(len(bank))])
    col = []
    for row in rows:
        terms = [conjunction([-(offset+1+j) for j in range(len(bank)) if not row >> j & 1])
                 for offset in (0,len(bank))]
        col.append(disjunction(terms))
    @lru_cache(None)
    def invalid(i,j,witnesses):
        return conjunction([col[i],col[j],*(-col[52+r] for r in witnesses)])
    for c in packs:
        ns = c['pivots']
        tests = [[r] for r in ns] + ([ns] if len(ns)==2 else [])
        bad = set()
        for pivots, flags in zip(tests,c['flags'],strict=True):
            for i,j in combinations(sorted(flags),2):
                common = rows[i] & rows[j]
                witnesses = tuple(r for r in pivots if common & ~rows[52+r] == 0)
                assert witnesses
                bad.add(invalid(i,j,witnesses))
        clauses.append(sorted(bad))
    for canonical in targets:
        clauses.append([c for i,c in enumerate(col[:52]) if not canonical >> i & 1] +
                       [-c for i,c in enumerate(col[52:],52) if canonical >> i & 1])
    if fixed is not None:
        clauses.extend([[c if fixed >> i & 1 else -c] for i,c in enumerate(col)])
    return f'p cnf {last} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=int, choices=[4,5])
    parser.add_argument('--control', action='store_true')
    args = parser.parse_args()
    print(encode(args.stage,args.control),end='')
