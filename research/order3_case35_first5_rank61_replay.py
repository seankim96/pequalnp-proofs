"""Rebuild the rank-(5,61) rows, optimum projection, and continuation certificates."""
from functools import reduce
from itertools import combinations
import json
from operator import and_, or_
from pathlib import Path
import re

from order3_case35_joint_pivots import factorized_solver, support_cover
from order3_case35_repair_audit import unions
from order3_case35_rank3_third_or import digest
from order3_case35_star_packings import PREFIX13, POINT7
from order3_prefix_search import test_rows

ROOT = Path(__file__).with_name("results")
FLAGS = (1 << 52) - 1
ALL = (1 << 520) - 1


def children(bank):
    # Intersect the factors containing each distinct nonempty positive support.
    supports = set()
    for col in bank:
        s = col & FLAGS
        supports.update([s, *(old & s for old in supports)])
    terms = {reduce(and_, (col for col in bank if s & ~col == 0), ALL) for s in supports}
    return unions(terms)


def survivors(bank, words, limit):
    covers = []
    for n in range(468):
        solve = support_cover({w & FLAGS for w in bank if not w >> (52+n) & 1})
        minimum = solve(FLAGS)
        if minimum >= limit:
            covers.append((n, minimum, solve))
    joint = factorized_solver(bank)
    pending = []
    for k, w in enumerate(words):
        tight = []
        for n, minimum, solve in covers:
            cost = minimum if w >> (52+n) & 1 else min(minimum, 1 + solve(FLAGS & ~w))
            if cost > limit:
                break
            if cost == limit:
                tight.append(n)
        else:
            if not tight or joint([w], tight)(FLAGS) <= limit:
                pending.append(k)
    return pending


def main():
    raw = test_rows()
    rows = []
    for x, _ in raw:
        ws = [(x >> j) & 1 for j in range(26)]
        for is_and, a, b in (*PREFIX13, *POINT7):
            ws.append(ws[a] & ws[b] if is_and else ws[a] | ws[b])
        rows.append(ws)
    bank = tuple(sum(row[j] << i for i, row in enumerate(rows)) for j in range(43))
    for rank, a, b in [(5,30,36), (61,12,42)]:
        choice = unions(set(bank) | {w & bank[32] for w in bank})[rank]
        assert choice == bank[a] | bank[b]
        bank = (*bank, choice)
    cert = json.loads((ROOT/"case35-first5-r61-optimum-206.json").read_text())
    packed = [sum(((w >> i) & 1) << j for j, w in enumerate(bank)) for i in range(520)]
    assert packed[:52] == cert["positive_inputs"]
    assert [packed[52+i] for i in cert["negative_indices"]] == cert["negative_inputs"]
    theorem = "PlaneCase35First5Second61Optimum"
    statement = (ROOT.parent/"statements"/(theorem+".txt")).read_text().strip()
    proof = (ROOT.parents[1]/"lean/PEqualNP/Research"/(theorem+".lean")).read_text()
    assert "theorem PEqualNP.Research."+theorem+" : "+statement+" := by" in proof
    for label, key in [("ps", "positive_inputs"), ("ns", "negative_inputs")]:
        match = re.search(r"let "+label+r" : List Nat := (\[[0-9, ]+\])", statement)
        assert match and json.loads(match[1]) == cert[key]
    for pivot, indices in cert["packing_indices"].items():
        assert len(set(indices)) == len(indices) == 19 and all(0 <= i < 52 for i in indices)
        assert all(not (packed[i] & packed[j] & ~packed[52+int(pivot)]) for i,j in combinations(indices,2))
    dnf = cert["witness_terms"]
    assert len(dnf) == 19 and sum(len(t)-1 for t in dnf) == 3
    w = reduce(or_, (reduce(and_, (bank[j] for j in term)) for term in dnf))
    assert w & FLAGS == FLAGS
    assert [i for i in range(468) if not w >> (52+i) & 1] == cert["negative_indices"]
    active = {(61,):bank}
    edges = []
    for tag in ("third-0", "r61-fourth", "r61-fifth"):
        ledger = json.loads((ROOT/f"case35-first5-{tag}-206.json").read_text())
        jobs = [j for j in ledger["jobs"] if j["path"][0] == 61]
        assert set(active) == {tuple(j["path"]) for j in jobs}
        following = {}
        edge_count = 0
        for j in jobs:
            path = tuple(j["path"])
            cols = active[path]
            words = children(cols)
            assert j["verdict"] == "COMPLETE"
            assert len(words) == j["count"] and digest(words) == j["choices_sha256"]
            actual = survivors(cols, words, 19-len(path))
            assert actual == j["survivors"]
            following.update({(*path, k): (*cols, words[k]) for k in actual})
            edge_count += len(words)
        active = following
        edges.append(edge_count)
    assert not active
    print("Rank 61 closed. Candidate counts:", edges)


if __name__ == "__main__":
    main()
