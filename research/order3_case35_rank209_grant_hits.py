"""Replay the two-pivot filter and all descendants of the rank-209 second OR."""
import ast
import json
import re
from itertools import combinations

from order3_case35_first5_rank61_replay import ROOT, children, survivors, unions
from order3_case35_rank3_third_or import digest
from order3_case35_star_packings import PREFIX13, POINT7
from order3_prefix_search import test_rows


def replay():
    rows = []
    for raw, _ in test_rows():
        wires = [bool(raw >> j & 1) for j in range(26)]
        for is_and, i, j in (*PREFIX13, *POINT7):
            wires.append(wires[i] and wires[j] if is_and else wires[i] or wires[j])
        rows.append(wires)
    bank = tuple(sum(row[j] << i for i, row in enumerate(rows)) for j in range(43))
    for rank, left, right in [(5,30,36),(209,11,42)]:
        col = unions(set(bank) | {w & bank[32] for w in bank})[rank]
        assert col == bank[left] | bank[right]
        bank = (*bank,col)
    inputs = [sum(((w >> i) & 1) << j for j,w in enumerate(bank)) for i in range(520)]
    stmt = (ROOT.parent/"statements/PlaneCase35Rank209GrantHits.txt").read_text().strip()
    proof = (ROOT.parents[1]/"lean/PEqualNP/Research/PlaneCase35Rank209GrantHits.lean").read_text()
    assert stmt in proof
    assert ast.literal_eval(re.search(r'let positive : List Nat := (\[.*\])',stmt)[1]) == inputs[:52]
    pivots = (48,377)
    assert ast.literal_eval(re.search(r'fun r => \((\[.*?\]) : List Nat',stmt)[1]) == [inputs[52+i] for i in pivots]
    packs = ast.literal_eval(re.search(r'\(\((\[\[.*?\]\]) : List \(List Nat\)',stmt)[1])
    words = children(bank)
    keep = set(range(len(words)))
    for flags, pivot in zip(packs,pivots,strict=True):
        assert len(set(flags)) == len(flags) == 19
        assert all(a & b & ~inputs[52+pivot] == 0 for a,b in combinations(flags,2))
        mask = sum(1 << inputs[:52].index(v) for v in flags)
        accepted = {i for i,w in enumerate(words) if not w >> (52+pivot) & 1 and (w & mask).bit_count() >= 2}
        # Each operand is a conjunction false on this pivot, hence hits at most one packed row.
        assert all((words[i] & mask).bit_count() == 2 for i in accepted)
        print("pivot",pivot,"retained",len(accepted),"of",len(words))
        keep &= accepted
    print("both pivots retained",len(keep))
    active = {(209,): bank}
    for tag in ("third-0-206","r209-fourth-208","r209-fifth-208"):
        stage = json.loads((ROOT/f"case35-first5-{tag}.json").read_bytes())
        jobs = [j for j in stage["jobs"] if j["path"][0] == 209]
        assert {tuple(j["path"]) for j in jobs} == set(active)
        following = {}
        for j in jobs:
            path = tuple(j["path"])
            cols = active[path]
            choices = children(cols)
            assert len(choices) == j["count"] and digest(choices) == j["choices_sha256"]
            retained = survivors(cols,choices,19-len(path))
            assert j["verdict"] == "COMPLETE" and retained == j["survivors"]
            if len(path) == 1:
                assert set(retained) <= keep
            following.update({(*path,k): (*cols,choices[k]) for k in retained})
        print(tag,"nodes",len(jobs),"candidates",sum(j["count"] for j in jobs),"survived",len(following))
        active = following
    assert not active


if __name__ == "__main__":
    replay()
