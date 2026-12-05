"""Replay the fourth-OR operand reduction at ranks (13,82,2640) on the original rows."""
import json
import re
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import and_
from pathlib import Path

from order3_case35_first10_certify import audit_root
from order3_case35_first5_rank61_replay import ALL, children
from order3_case35_first9_rank464_packings import certifies, obligations
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_h19_masked_point_pairs import parent_pool

ROOT = Path(__file__).resolve().parent
PIVOTS = [46, 198]
FLAGS = [[51, 47, 41, 39, 34, 31, 30, 27, 22, 17, 16, 15, 11, 18, 28, 8, 4, 29], [51, 47, 43, 41, 39, 34, 42, 30, 28, 27, 20, 18, 17, 40, 15, 8, 5, 29]]
CLIQUE_BUDGET = 10000


def refine_packings(positives, negatives, masks):
    """Find a packing missed by a candidate. Each recorded packing is a witness."""
    indices = list(PIVOTS)
    groups = list(FLAGS)
    remaining = set(masks)
    calls = Counter()
    for pivot in PIVOTS:
        n = negatives[pivot]
        graph = [sum(1 << j for j,q in enumerate(positives) if i != j and not (x & q & ~n))
                 for i,x in enumerate(positives)]
        for mask in sorted(remaining):
            if mask not in remaining:
                continue
            missed = sum(1 << i for i,x in enumerate(positives) if mask & x != mask)
            induced = tuple(adj & missed if missed >> i & 1 else 0 for i,adj in enumerate(graph))
            status, rows = find_pack(induced, 18, CLIQUE_BUDGET)
            calls[status] += 1
            if rows:
                assert len(set(rows)) == 18
                assert all(not (positives[i] & positives[j] & ~n) for i,j in combinations(rows,2))
                indices.append(pivot)
                groups.append(list(rows))
                remaining = {m for m in remaining if any(m & positives[i] == m for i in rows)}
    return indices, groups, remaining, calls


def main():
    audit_root(82, 13)
    bank = tuple(parent_pool())
    # Counts are invariant under simultaneous row and column permutations.
    # A bank isomorphism sending one marked grant to the other would preserve them.
    marked_supports = {
        rank: sum(bool(w & grant) for w in bank)
        for rank,grant in [(12,bank[30] | bank[37]), (13,bank[31] | bank[37])]
    }
    assert marked_supports == {12:7, 13:9}
    bank += (bank[31] | bank[37],)
    bank += (bank[0] | bank[12],)
    third = bank[13] | bank[42]
    assert children(bank)[2640] == third
    bank += (third,)
    positives = [transpose(bank, i) for i in range(52)]
    negatives = [transpose(bank, i+52) for i in range(468)]
    packed = [[positives[i] for i in group] for group in FLAGS]
    pivots = [negatives[r] for r in PIVOTS]
    for group, pivot in zip(packed, pivots, strict=True):
        assert len(set(group)) == 18
        assert all((x & y) & ~pivot == 0 for x,y in combinations(group, 2))

    profiles = {}
    for i,x in enumerate(packed[0]):
        for j,y in enumerate(packed[1]):
            common = x & y
            mask = common
            while mask:
                if all(mask & ~n for n in pivots):
                    assert mask not in profiles
                    profiles[mask] = (i,j)
                mask = (mask-1) & common
    initial_count = len(profiles)
    indices, groups, remaining, calls = refine_packings(positives, negatives, profiles)
    packed = [[positives[i] for i in group] for group in groups]
    pivots = [negatives[r] for r in indices]
    for mask in list(profiles):
        slots = [[k for k,row in enumerate(pack) if mask & row == mask] for pack in packed]
        assert all(len(hit) <= 1 for hit in slots)
        if all(slots):
            profiles[mask] = tuple(hit[0] for hit in slots)
        else:
            del profiles[mask]
    assert set(profiles) == remaining
    masks = sorted(profiles)
    statement = (ROOT/'statements/PlaneCase35TenPackingMenu.txt').read_text()
    for key, expected in [('positive',positives),('allowed',masks)]:
        found = re.search(r'let '+key+r' : List Nat := (\[[^\n]+\])', statement)
        assert found and json.loads(found[1]) == expected
    assert str(pivots)+' : List Nat' in statement and str(packed)+' : List (List Nat)' in statement
    values = {m:reduce(and_, (w for j,w in enumerate(bank) if m >> j & 1), ALL) for m in masks}
    pairs = [(m,n) for m,n in combinations(masks,2)
             if all(x != y for x,y in zip(profiles[m],profiles[n],strict=True))]
    words = {values[m] | values[n] for m,n in pairs}
    records = [json.loads(x) for x in (ROOT/'results/case35-first13-r82-proofs-220.jsonl').read_text().splitlines()]
    record, = (r for r in records if r['path'] == [13,82,2640])
    # Compress the certificate family for the finite output table. Try single-pivot
    # packings separately to record which outputs require a stronger witness here.
    covers = []
    single_pivot = set()
    for certificate in record['packing']['certificates']:
        piv = certificate['pivots']
        tests = obligations(positives, negatives, piv, certificate['flags'], 17)
        covered = {word for word in words if certifies(tests, word)}
        covers.append(covered)
        if len(piv) == 1:
            single_pivot.update(covered)
    pending = set(words)
    chosen = []
    while pending:
        k = max(range(len(covers)), key=lambda j: len(covers[j] & pending))
        assert covers[k] & pending
        chosen.append(k)
        pending.difference_update(covers[k])
    for k in reversed(chosen.copy()):
        if set().union(*(covers[j] for j in chosen if j != k)) == words:
            chosen.remove(k)
    owners = {word: frozenset(j for j,cov in enumerate(covers) if word in cov) for word in words}
    disjoint = []
    occupied = set()
    for word in sorted(words, key=lambda w: (len(owners[w]), w)):
        if occupied.isdisjoint(owners[word]):
            disjoint.append(word)
            occupied.update(owners[word])
    assert all(owners[w] and owners[w].isdisjoint(owners[v]) for w,v in combinations(disjoint,2))
    # Pairwise disjoint sets of covering certificates give the matching lower bound.
    assert len(disjoint) == len(chosen) == 17
    private_outputs = []
    for k in chosen:
        others = set().union(*(covers[j] for j in chosen if j != k))
        private_outputs.append(hex(min(covers[k] - others)))
    assert set().union(*(covers[k] for k in chosen)) == words
    print(json.dumps(dict(path=record['path'],pivot_indices=indices,packing_indices=groups,
                          clique_budget=CLIQUE_BUDGET,clique_calls=dict(calls),
                          marked_intersecting_columns=marked_supports,initial_masks=initial_count,masks=masks,slots=[profiles[m] for m in masks],
                          arities=dict(sorted(Counter(m.bit_count() for m in masks).items())),
                          distinct_slot_pairs=len(pairs),distinct_outputs=len(words),
                          uncovered_outputs=len(pending),single_pivot_outputs=len(single_pivot),
                          covering_certificate_indices=chosen,private_output_witnesses=private_outputs,
                          disjoint_owner_outputs=[hex(w) for w in disjoint]),separators=(',',':')))


if __name__ == '__main__':
    main()
