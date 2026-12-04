"""Reconstruct the rank 82 branch and its pivot-46 Lean projection from raw rows."""
import json
import re

from order3_case35_first5_rank61_replay import ROOT, children, survivors, unions
from order3_case35_rank3_third_or import digest
from order3_case35_star_packings import PREFIX13, POINT7
from order3_prefix_search import test_rows


def audit():
    rows = []
    for x, _ in test_rows():
        wires = [bool(x & (1 << j)) for j in range(26)]
        for is_and, a, b in (*PREFIX13, *POINT7):
            wires.append(wires[a] and wires[b] if is_and else wires[a] or wires[b])
        rows.append(wires)
    bank = tuple(sum(row[j] << i for i, row in enumerate(rows)) for j in range(43))
    for rank, a, b in [(5, 30, 36), (82, 0, 12)]:
        choices = unions(set(bank) | {w & bank[32] for w in bank})
        grant = choices[rank]
        assert grant == bank[a] | bank[b]
        bank = (*bank, grant)
    packed = [sum(((w >> i) & 1) << j for j, w in enumerate(bank)) for i in range(520)]
    stmt = (ROOT.parent/"statements/PlaneCase35Grant2700Saving.txt").read_text().strip()
    assert json.loads(re.search(r"let ps : List Nat := (\[[^\]]+\])", stmt)[1]) == packed[:52]
    assert int(re.search(r"let pivot : Nat := (\d+)", stmt)[1]) == packed[52+46]
    assert "if x.testBit 13 || x.testBit 42 then x + 2^45 else x" in stmt
    assert stmt in (ROOT.parents[1]/"lean/PEqualNP/Research/PlaneCase35Grant2700Saving.lean").read_text()
    for tag, path, limit, expected in [
            ("third-0-206", [82], 18, [2700]), ("fourths-207", [82,2700], 17, [])]:
        stage = json.loads((ROOT/f"case35-first5-{tag}.json").read_text())
        job, = [j for j in stage["jobs"] if j["path"] == path]
        choices = children(bank)
        assert job["verdict"] == "COMPLETE" and job["count"] == len(choices)
        assert job["choices_sha256"] == digest(choices)
        assert survivors(bank, choices, limit) == job["survivors"] == expected
        if expected:
            third = choices[2700]
            assert third == bank[13] | bank[42]
            bank = (*bank, third)
        print(path, len(choices), expected)


if __name__ == "__main__":
    audit()
