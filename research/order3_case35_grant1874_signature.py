"""Replay the common-signature projection after first OR 1874, with bank and row IDs bound to the ledger."""
from itertools import combinations
from pathlib import Path
import gzip
import hashlib
import json

from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_joint_pivots import direct_cover

CHECKPOINT = Path("research/results/case35-grant1874-complete-183.json.gz")


def audit():
    data = json.loads(gzip.decompress(CHECKPOINT.read_bytes()))
    archive = gzip.decompress(Path(data["parent_archive"]).read_bytes())
    assert hashlib.sha256(archive).hexdigest() == data["parent_inflated_sha256"]
    first = data["packing"]["first"]
    assert first == 1874
    base = tuple(parent_pool())
    word = int(json.loads(archive)[first], 16)
    assert word == base[6] | base[10]
    bank = (*base, word)
    profile = data["signature_cover_profile"]
    budget = data["suffix_or_budget"]
    assert budget == 19  # Before charging the first OR.
    pivots = [n for n in range(468) if cover_solver(bank, n)(FLAGS) == budget]
    assert pivots == profile["tight_rows"] == [46, 377, 379]
    assert direct_cover(bank, pivots)(FLAGS) == budget
    minima = [direct_cover(bank, sorted(set(pivots) | {n}))(FLAGS) for n in range(468)]
    assert minima == profile["joint_minima"]
    candidates = [n for n, cost in enumerate(minima) if cost <= budget and n not in pivots]
    assert candidates == profile["candidates"]
    maxima = [set(group) for group in profile["maximal"]]
    barriers = {tuple(group): cost for group, cost in profile["minimal"]}
    for group, cost in barriers.items():
        assert direct_cover(bank, sorted(set(pivots) | set(group)))(FLAGS) == cost > budget
    # Recompute every possible subset, including the empty subset and both maxima.
    feasible = 0
    best = 0
    for size in range(len(candidates) + 1):
        for subset in combinations(candidates, size):
            group = set(subset)
            cost = direct_cover(bank, sorted(set(pivots) | group))(FLAGS)
            assert (cost <= budget) == any(group <= maximum for maximum in maxima)
            assert (cost > budget) == any(set(pair) <= group for pair in barriers)
            if cost <= budget:
                feasible += 1
                best = max(best, len(pivots) + size)
    assert (feasible, best) == (11, 6)
    print(f"{len(minima)} row minima, {2**len(candidates)} subsets, {feasible} feasible; "
          f"all-false class has at most {best} negative rows")


if __name__ == "__main__":
    audit()
