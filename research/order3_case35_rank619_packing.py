"""Emit a pairwise-incompatibility certificate at a nonconstant third grant."""
from itertools import combinations
import json
from order3_case35_rank3_third_or import unions
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver


def solve(rank=None):
    b = tuple(parent_pool())
    base = (*b, b[28] | b[34])
    assert unions(set(base) | {w & b[32] for w in base})[619] == b[15] | b[22]
    bank = (*base, b[15] | b[22])
    words = unions(canonical_terms(bank)[1])
    rank = len(words)//2 if rank is None else rank
    bank = (*bank, words[rank])
    # Check the third OR's physical operands and the raw rows used by Lean.
    assert words[rank] == (bank[8] & bank[25]) | (bank[26] & bank[41])
    from order3_prefix_search import test_rows
    from order3_case35_star_packings import PREFIX13, POINT7
    rows = [transpose(bank,i) for i in range(520)]
    for i,(raw,_) in enumerate(test_rows()):
        assert raw == rows[i] % (1<<26)
        bits=[(raw>>j)&1 for j in range(26)]
        for is_and,j,k in (*PREFIX13,*POINT7,(False,28,34),(False,15,22)):
            bits.append(bits[j]&bits[k] if is_and else bits[j]|bits[k])
        bits.append((bits[8]&bits[25]) | (bits[26]&bits[41]))
        assert sum(v<<j for j,v in enumerate(bits)) == rows[i]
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
    return dict(second_rank=619,third_rank=rank,word=hex(words[rank]),nodes_per_graph=5000,
                positive_packs=singles,joint_pack=joint,search_statuses=statuses,
                positives=[rows[f] for f in range(52)], negatives={n:rows[52+n] for n in singles})

if __name__=='__main__':
    print(json.dumps(solve()))
