"""Verify the unique minimum shared mask bank for the two-operation receiver menu."""
import gzip
import json
from pathlib import Path

from order3_case35_weighted_receiver_menu import guard_costs, observations, prefix_sources, verify


def main():
    wires = prefix_sources()
    present = set(wires)
    table = observations()
    costs = guard_costs(table)
    path = Path(__file__).with_name("results") / "case35-weighted-receiver-menu-76.json.gz"
    with gzip.open(path, "rt") as stream:
        records = json.load(stream)
    menu = records[0]["menu"]
    if [r["price"] for r in records] != [1, 1, 0] or [r["scale"] for r in records] != [1, 0, 1]:
        raise ValueError("unexpected objectives")
    for record in records:
        if record["menu"] != menu:
            raise ValueError("expected a single simultaneous witness")
        verify(table, costs, record)

    def masks(layout):
        i, j, mask = layout
        return {wires[k] & wires[32] for b, k in enumerate((i, j)) if mask & (1 << b)} - present

    wanted = (14, 16, 18, 19, 23)
    bank = {wires[k] & wires[32] for k in wanted}
    used = set().union(*(masks(p) for p in menu))
    if len(bank) != len(wanted) or used != bank:
        raise ValueError("shared bank upper bound failed")
    negative = ((1 << 468) - 1) << 52
    for k in wanted:
        layout = (0, k, 2)
        obligation = table[layout][1] ^ negative
        donors = [p for p, (_, either) in table.items() if not obligation & ~(either ^ negative)]
        if donors != [layout] or masks(layout) != {wires[k] & wires[32]}:
            raise ValueError(f"OR witness failed to force mask of wire {k}")
        print("forced layout and shared mask", layout, k)
    print("available mask columns, necessary and sufficient masks, feasible layouts, menu size",
          len(set().union(*(masks(p) for p in table))), len(bank),
          sum(masks(p) <= bank for p in table), len(menu))


if __name__ == "__main__":
    main()
