"""Reconstruct the four pivots, their pair packings, and third grants covered."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import re

from order3_prefix_search import test_rows
from order3_case35_star_packings import PREFIX13, POINT7
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_rank3_third_or import unions
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_h19_masked_point_pairs import parent_pool


def certificate():
    pivots = [46,197,263,273]
    b = tuple(parent_pool())
    base = (*b, b[28] | b[34])
    second = unions(set(base) | {w & b[32] for w in base})[2011]
    assert second == b[5] | b[42]
    bank = (*base,second)
    rows = [transpose(bank,i) for i in range(520)]
    assert [r % (1<<26) for r in rows] == [x for x,_ in test_rows()]
    for idx, (raw, _) in enumerate(test_rows()):
        wires = [(raw>>j)&1 for j in range(26)]
        for op,j,k in (*PREFIX13,*POINT7,(False,28,34),(False,5,42)):
            wires.append(wires[j]&wires[k] if op else wires[j]|wires[k])
        assert sum(v<<j for j,v in enumerate(wires)) == rows[idx]
    lean = (Path(__file__).resolve().parents[1] /
            'lean/PEqualNP/Research/PlaneCase35Rank2011PivotHits.lean').read_text()
    def declaration(name):
        pattern = rf'^private def {name}[^\n]*? := (\[[0-9, ]+\])'
        return json.loads(re.search(pattern,lean,re.M)[1])
    assert declaration('positiveRows') == [x|(1<<45) for x in rows[:52]]
    assert declaration('negative') == [rows[52+n]|(1<<45) for n in pivots]

    def pack(ns, size):
        adj = [0]*52
        for i,j in combinations(range(52),2):
            if any(rows[i] & rows[j] & ~rows[52+n] == 0 for n in ns):
                adj[i] |= 1<<j
                adj[j] |= 1<<i
        status, ps = find_pack(adj,size,5000)
        if status != 'FOUND':
            raise RuntimeError(status)
        assert len(set(ps)) == size
        for i,j in combinations(ps,2):
            assert any(all(not(w>>i & w>>j & 1) or w>>(52+n)&1 for w in bank) for n in ns)
        return ps
    singles = [pack([n],18) for n in pivots]
    pairs = [pack(ns,19) for ns in combinations(pivots,2)]
    terms, canonical = canonical_terms(bank)
    # Distinct operand pairs can have identical OR truth columns.
    counts = Counter(sum(((w>>(52+n))&1)<<i for i,n in enumerate(pivots)) for w in terms)
    covered_pairs = 0
    for x, nx in counts.items():
        for y, ny in counts.items():
            if x <= y and (x|y).bit_count() >= 2:
                covered_pairs += nx*(nx+1)//2 if x == y else nx*ny
    words = unions(canonical)
    histogram = Counter(sum(w>>(52+n)&1 for n in pivots) for w in words)
    return dict(root=2011,pivots=pivots,singles=singles,pairs=pairs,
                conjunctions=len(terms),operand_pairs=len(terms)*(len(terms)+1)//2,
                covered_operand_pairs=covered_pairs,nodes_per_pack=5000,choice_count=len(words),hits=sorted(histogram.items()))

if __name__ == '__main__':
    print(json.dumps(certificate(),separators=(',',':')))
