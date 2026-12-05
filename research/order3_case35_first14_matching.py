"""Replay the two rank-(14,32) packings and enumerate feasible operand hit profiles."""
import json
from itertools import combinations, product
from functools import reduce
from operator import and_

from order3_case35_first9_rank464_packings import obligations, certifies
from order3_case35_first_or_envelopes import dominates
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, digest, parent_pool, transpose, unions

ROOT = Path(__file__).resolve().parent
PIVOTS = [377, 379]
PACKINGS = [[51, 49, 48, 46, 43, 37, 35, 31, 50, 28, 27, 22, 29, 18, 17, 14, 11, 4, 3], [51, 48, 44, 41, 37, 34, 31, 50, 27, 22, 29, 17, 14, 11, 18, 28, 49, 4, 3]]


def replay():
    audit_root(32, 14)
    bank = tuple(parent_pool())
    for rank in (14, 32):
        bank += (unions(set(bank) | {w & bank[32] for w in bank})[rank],)
    positives = [transpose(bank, i) for i in range(52)]
    negatives = [transpose(bank, 52 + r) for r in PIVOTS]
    packs = [[positives[i] for i in indices] for indices in PACKINGS]
    for pack, neg in zip(packs, negatives):
        assert len(set(pack)) == len(pack) == 19
        assert all((a & b) & ~neg == 0 for a, b in combinations(pack, 2))
    name = 'PlaneCase35First14Second32Matching'
    statement = (ROOT/'statements'/(name + '.txt')).read_text().strip()
    assert 'let positive : List Nat := ' + str(positives) in statement
    assert '(' + str(negatives) + ' : List Nat)' in statement
    assert '(' + str(packs) + ' : List (List Nat))' in statement
    source = (ROOT.parent/'lean/PEqualNP/Research'/(name + '.lean')).read_text()
    assert f'theorem PEqualNP.Research.{name} :\n  {statement} := by' in source

    # Any conjunction hitting both chosen rows is a subset of their common mask.
    # The full common mask is therefore a witness whenever any such mask can miss both pivots.
    profiles = []
    for i, j in product(range(19), repeat=2):
        mask = packs[0][i] & packs[1][j]
        if all(mask & ~n for n in negatives):
            assert all([k for k, x in enumerate(pack) if mask & x == mask] == [want]
                       for pack, want in zip(packs, (i, j)))
            profiles.append((i, j))
    assert [i for i, _ in profiles] == list(range(19))
    permutation = [j for _,j in profiles]
    assert sorted(permutation) == list(range(19))
    assert 'j.val = (' + str(permutation) + ' : List Nat).getD i.val 0' in statement
    pairs = [(a, b) for a, b in combinations(profiles, 2) if a[0] != b[0] and a[1] != b[1]]
    patterns = {(tuple(sorted((i, k))), tuple(sorted((j, l)))) for (i, j), (k, l) in pairs}
    words = children(bank)
    live = []
    for rank, w in enumerate(words):
        if any(w >> (52+r) & 1 for r in PIVOTS):
            continue
        hits = tuple(tuple(k for k, f in enumerate(pack) if w >> f & 1) for pack in PACKINGS)
        if hits in patterns:
            live.append(rank)
    node = json.loads((ROOT/'results/case35-first14-r32-thirds-221.json').read_text())['jobs'][0]
    assert node['choices_sha256'] == digest(words) and set(node['survivors']) <= set(live)
    # Replay all raw masks, including distinct masks with identical behavior on the tests.
    operands = {}
    for i,j in profiles:
        common = packs[0][i] & packs[1][j]
        m = common
        while m:
            if all(m & ~n for n in negatives):
                assert m not in operands
                operands[m] = (i,j)
            m = (m-1) & common
    values = {m: reduce(and_, (w for k,w in enumerate(bank) if m >> k & 1)) for m in operands}
    outputs = set()
    raw_pairs = 0
    for a,b in combinations(operands,2):
        if all(x != y for x,y in zip(operands[a],operands[b],strict=True)):
            raw_pairs += 1
            outputs.add(values[a] | values[b])
    records = (ROOT/'results/case35-first14-r32-proofs-221.jsonl').read_text().splitlines()
    record, = (r for line in records if (r := json.loads(line))['path'] == [14,32])
    negative_rows = [transpose(bank,52+i) for i in range(468)]
    pending = set(outputs)
    for c in record['packing']['certificates']:
        tests = obligations(positives,negative_rows,c['pivots'],c['flags'],18)
        pending = {w for w in pending if not certifies(tests,w)}
    survivors = [words[k] for k in node['survivors']]
    assert set(survivors) <= pending
    assert all(any(dominates(v,w) for v in survivors) for w in pending)
    survivor, = pending
    assert survivors == [survivor] and survivor == bank[13] | bank[44]
    realizations = [(a,b) for a,b in combinations(operands,2)
                    if (values[a] | values[b]) == survivor and
                    all(x != y for x,y in zip(operands[a],operands[b],strict=True))]
    assert realizations
    factors = [[a,b] if a < b else [b,a] for a,b in realizations]
    return dict(surviving_rank=node['survivors'][0],surviving_mask_pairs=sorted(factors),raw_masks=len(operands),raw_pairs=raw_pairs,raw_outputs=len(outputs),
                escaping_packings=len(pending),dominating_canonical=len(survivors),pivots=PIVOTS, packing_indices=PACKINGS, profiles=profiles,
                unordered_operand_profile_pairs=len(pairs), output_hit_patterns=len(patterns),
                canonical_candidates=len(words), passing_necessary_test=live,
                canonical_menu_sha256=digest(words))


if __name__ == '__main__':
    print(json.dumps(replay(), separators=(',', ':')))
