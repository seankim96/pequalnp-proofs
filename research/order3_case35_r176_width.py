"""Reconstruct the pivot certificate and a width-17 CNF on the 520 labelled rows."""
from collections import Counter
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose


def replay():
    audit_root(176, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37], bank[0] | bank[8])
    third = children(bank)[2641]
    assert third == bank[13] | bank[42]
    bank += (third,)
    ps = [transpose(bank, row) for row in range(52)]
    ns = [transpose(bank, row + 52) for row in range(468)]
    counts = Counter()
    clauses = []
    for row, negative in enumerate(ns):
        differences = set(p & ~negative for p in ps)
        uncovered = [d for d in differences if not any(e != d and e & d == e for e in differences)]
        wires = []
        while uncovered:
            k = max(range(46), key=lambda j: sum(d >> j & 1 for d in uncovered))
            assert any(d >> k & 1 for d in uncovered)
            wires.append(k)
            uncovered = [d for d in uncovered if not (d >> k & 1)]
        mask = sum(1 << k for k in wires)
        assert mask.bit_count() <= 17 and mask & negative == 0 and all(mask & p for p in ps)
        counts[len(wires)] += 1
        clauses.append(mask)
        if row == 41:
            pivot_wires = wires
    assert all(any(c & n == 0 for c in clauses) for n in ns)
    flags = [51,47,41,39,34,30,22,27,15,11,10,28,31,6,8,4,29]
    diffs = [ps[i] & ~ns[41] for i in flags]
    assert all(d and all(not (d & e) for e in diffs[:i]) for i,d in enumerate(diffs))
    root = Path(__file__).resolve().parents[1]
    name = "PlaneCase35R176PivotWidth"
    stmt = (root / "research/statements" / (name + ".txt")).read_text().strip()
    proof = (root / "lean/PEqualNP/Research" / (name + ".lean")).read_text()
    assert stmt in proof and "#" + str(ps) in stmt and f"pivot : BitVec 46 := {ns[41]}" in stmt
    assert "#" + str(flags) in proof and "#" + str(pivot_wires) in proof
    print("Widths of constructed clauses:", dict(sorted(counts.items())))
    print("Pivot 41 needs 17 inputs; all 520 classifications reproduced.")


if __name__ == "__main__":
    replay()
