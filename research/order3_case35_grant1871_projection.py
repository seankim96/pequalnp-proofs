"""Verify the 19-term DNF projection after first OR 1871."""
from itertools import combinations
from pathlib import Path
import re

from order3_case35_grant1584_packing import transpose
from order3_case35_initial_cover import FLAGS
from order3_case35_joint_pivots import direct_cover


def verify_projection(bank, result, recompute):
    pivots = {46, 379}
    minima = result["triple_minima"]
    assert len(minima) == 468
    if recompute:
        for r, minimum in enumerate(minima):
            assert direct_cover(bank, sorted(pivots | {r}))(FLAGS) == minimum
    lattice = result["subfamilies"]
    candidates = lattice["candidates"]
    assert candidates == [r for r, v in enumerate(minima) if v <= 19 and r not in pivots]
    maxima = list(map(set, lattice["maximal"]))
    barriers = [(set(group), cost) for group, cost in lattice["minimal"]]
    for group in maxima:
        assert group <= set(candidates)
        assert direct_cover(bank, sorted(group | pivots))(FLAGS) == 19
    for group, cost in barriers:
        assert group <= set(candidates) and cost > 19
        assert direct_cover(bank, sorted(group | pivots))(FLAGS) == cost
    feasible_subsets = 0
    for size in range(len(candidates) + 1):
        for subset in combinations(candidates, size):
            group = set(subset)
            feasible = any(group <= maximum for maximum in maxima)
            impossible = any(barrier <= group for barrier, _ in barriers)
            assert feasible != impossible
            feasible_subsets += int(feasible)
    assert feasible_subsets == 129
    best = max(len(group | pivots) for group in maxima)
    assert best == 8

    # Reconstruct every native gate and its packed 520-row truth table.
    circuit = result["circuit"]
    wires = list(bank)
    gates = []
    def gate(op, a, b):
        gates.append((op, a, b))
        wires.append(wires[a] & wires[b] if op == "and" else wires[a] | wires[b])
        return len(wires) - 1

    outputs = []
    for term in circuit["terms"]:
        assert 0 < term < 1 << len(bank)
        head, *tail = [i for i in range(len(bank)) if term >> i & 1]
        for j in tail:
            head = gate("and", head, j)
        outputs.append(head)
    head, *tail = outputs
    for j in tail:
        head = gate("or", head, j)
    assert wires[head] & FLAGS == FLAGS
    rejected = [r for r in range(468) if not (wires[head] >> (52 + r) & 1)]
    assert rejected == circuit["rejected_negatives"] and len(rejected) == best
    assert pivots <= set(rejected)
    assert len(gates) == 22 and len(tail) == 18
    positives = [transpose(bank, i) for i in range(52)]
    negatives = [transpose(bank, 52 + r) for r in rejected]
    name = "PlaneGrant1871ProjectedOptimum"
    statement = Path(f"research/statements/{name}.txt").read_text()
    assert statement.startswith(f"let ps : List Nat := {positives}\n  let ns : List Nat := {negatives}\n")
    source = Path(f"lean/PEqualNP/Research/{name}.lean").read_text()
    native = [(op, int(a), int(b)) for op, a, b in re.findall(r"⟨\.(or|and), \[(\d+), (\d+)\]⟩", source)]
    assert native == gates and f"], {head}⟩" in source
