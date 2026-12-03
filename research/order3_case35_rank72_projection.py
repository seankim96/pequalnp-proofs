"""Check the rank-72 native witness and packing against the 520 project tests."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import re

from order3_case35_second_or_batch import candidates
from order3_case35_grant1584_packing import transpose


def audit(checkpoint, source):
    base, words, _ = candidates(checkpoint)
    bank = (*base, words[72])
    masks = [transpose(bank, i) for i in range(520)]
    src = source.read_text()

    def values(name):
        match = re.search(r'def ' + name + r' : List Nat := (\[[^\n]+\])', src)
        return json.loads(match.group(1))

    assert masks[:52] == values('positives')
    negatives = [46, 104, 106, 198, 199, 224]
    assert [masks[52+r] for r in negatives] == values('pivots')
    packed = values('pack0')
    assert len(set(packed)) == 18 and set(packed) <= set(masks[:52])
    assert all(a & b & ~masks[52+46] == 0 for a,b in combinations(packed,2))
    witness = src.split('private def witness : Circuit :=', 1)[1].split('private theorem', 1)[0]
    gates = [(op, int(i), int(j)) for op, i, j in re.findall(r'⟨\.(and|or),\[(\d+),(\d+)\]⟩', witness)]
    out = int(re.search(r'\],\s*(\d+)⟩', witness).group(1))
    assert len(gates) == 20 and sum(op == 'or' for op,_,_ in gates) == 17
    wires = list(bank)
    for op, i, j in gates:
        assert 0 <= i < len(wires) and 0 <= j < len(wires)
        wires.append((wires[i] | wires[j]) if op == 'or' else (wires[i] & wires[j]))
    positive_hits = [r for r in range(52) if wires[out] >> r & 1]
    rejected = [r for r in range(468) if not wires[out] >> (52+r) & 1]
    assert len(positive_hits) == 52 and rejected == negatives
    return dict(rank=72, positive_count=len(positive_hits), rejected_negative_rows=rejected,
                accepted_negative_count=468-len(rejected), packed_positive_rows=[masks.index(m) for m in packed],
                packing_pivot=46, pair_checks=153, and_count=3, or_count=17, gate_count=20,
                gates=gates, output=out)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--checkpoint', type=Path, default=Path('research/results/case35-grant1584-or-bound-169.json.gz'))
    p.add_argument('--source', type=Path, default=Path('lean/PEqualNP/Research/PlaneGrant1584Rank72ExactOr.lean'))
    args = p.parse_args()
    print(json.dumps(audit(args.checkpoint, args.source), separators=(',', ':')))
