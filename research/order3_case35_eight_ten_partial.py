"""Replay the partial OR(8,10) exclusions on the session-67 frontier."""
import gzip
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_h19_first_or import parent_pool
from order3_case35_h19_or4_44 import prune_sources
from order3_case35_point_seven_probes import replay
from order3_case35_star_preloads import dominates

root = Path(__file__).parent / "results"
frontier = gzip.decompress((root / "case35-h19-8-10-sixth-frontier-67.json.gz").read_bytes())
assert sha256(frontier).hexdigest() == "dec11dd9e4852b87cae23671b427e88653481de77ed6c201292a420effb0e768"
initial = json.loads(frontier)
assert not initial["dependent"]
products = {int(value, 16) for value in initial["independent"]}
assert len(products) == 463
base = parent_pool()
guard = base[32]
first = base[3] & base[15]
record = json.loads((root / "case35-h19-8-10-explicit-68.json").read_text())
remaining = products.copy()
for witness in record["witnesses"]:
    a, d = (int(witness[key], 16) for key in ("a", "d"))
    pool = prune_sources([*base, a, d])
    def members(index):
        mask = int(record["masks"][index], 16)
        return [i for i in range(mask.bit_length()) if mask >> i & 1]

    cert = {
        "packs": [(j, members(k)) for j, k in witness["packs"]],
        "guard": members(witness["guard"]),
        "constants": [(i, members(k)) for i, k in witness["constants"]],
        "incompatible": [(i, j, members(k)) for i, j, k in witness["incompatible"]],
    }
    floor = replay(pool, cert, unique_paid_outputs=True)[-1]
    assert floor == witness["floor"] and floor > 19
    assert dominates(a, first) or dominates(a & guard, first)
    remaining = {p for p in remaining if not (dominates(d, p) or dominates(d & guard, p))}
assert sorted(map(hex, remaining)) == record["remaining"]
print("OR(8,10):", len(products) - len(remaining), "excluded;", len(remaining), "remaining")
