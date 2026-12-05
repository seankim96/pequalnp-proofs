"""Audit the 26 disjoint witnesses against the actual Case 35 rows and Lean arrays."""
import json
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose

def replay():
    audit_root(171, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[8] | bank[42],)
    assert children(bank)[2708] == bank[12] | bank[13]
    bank += (bank[12] | bank[13],)
    positive = [transpose(bank, i) for i in range(52)]
    negative = [transpose(bank, i) for i in range(52, 520)]
    root = Path(__file__).resolve().parent
    data = json.loads((root / "results/case35-first14-r171-witnesses-226.json").read_bytes())
    pairs = [(positive[i], negative[j]) for i,j in data["row_pairs"]]
    differences = [p & ~n for p,n in pairs]
    assert len(differences) == 26 and all(differences)
    assert all(a & b == 0 for i,a in enumerate(differences) for b in differences[:i])
    support = data["upper_support"]
    assert support.bit_count() == 26
    assert all(p & ~n & support for p in positive for n in negative)
    statement = (root / "statements/PlaneCase35Rank2708WireLowerBound.txt").read_text()
    for line, words in zip(statement.splitlines()[:2], zip(*pairs), strict=True):
        assert "#[" + ", ".join(map(str, words)) + "]" in line
    print("26 disjoint witnesses match the Lean arrays; 26-wire support hits all 24,336 differences.")

if __name__ == "__main__":
    replay()
