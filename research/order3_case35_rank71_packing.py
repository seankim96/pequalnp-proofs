"""Emit a pairwise-incompatibility certificate at a nonconstant third grant."""
from itertools import combinations
import json
import re
from pathlib import Path
from order3_case35_rank3_third_or import unions
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver


def solve():
    b = tuple(parent_pool())
    base = (*b, b[28] | b[34])
    assert unions(set(base) | {w & b[32] for w in base})[71] == b[0] | b[42]
    bank = (*base, b[0] | b[42])
    words = unions(canonical_terms(bank)[1])
    rank = len(words)//2
    bank = (*bank, words[rank])
    rows = [transpose(bank,i) for i in range(520)]
    tight = [r for r in range(468) if cover_solver(bank,r)(FLAGS)==18]
    statuses = []
    def pack(ns,size):
        adj = [0]*52
        for i,j in combinations(range(52),2):
            if any(rows[i] & rows[j] & ~rows[52+n] == 0 for n in ns):
                adj[i] |= 1<<j
                adj[j] |= 1<<i
        status, flags = find_pack(adj,size,5000)
        statuses.append(status)
        if status=='FOUND':
            assert len(set(flags))==size
            for i,j in combinations(flags,2):
                assert any(all(not (w>>i&1 and w>>j&1) or w>>(52+n)&1 for w in bank) for n in ns)
        return flags
    singles = {}
    joint = ()
    for n in tight:
        witness = pack([n],18)
        if witness:
            singles[n] = witness
            joint = pack(list(singles),19)
            if joint:
                break
    assert len(joint) == 19
    lean = Path("lean/PEqualNP/Research/PlaneCase35Rank71Packing.lean").read_text()
    examples = [(flags, [n]) for n, flags in singles.items()] + [(joint, list(singles))]
    for i, (flags, negatives) in enumerate(examples):
        for key, masks in (("p", [rows[f] for f in flags]), ("n", [rows[52+n] for n in negatives])):
            literal = re.search(rf"^def {key}{i} : List Nat := (.*)$",lean,re.M)
            assert literal and json.loads(literal[1]) == masks
    return dict(second_rank=71,third_rank=rank,word=hex(words[rank]),nodes_per_graph=5000,
                positive_packs=singles,joint_pack=joint,search_statuses=statuses)


if __name__=='__main__':
    print(json.dumps(solve()))
