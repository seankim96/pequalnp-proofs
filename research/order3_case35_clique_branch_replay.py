"""Replay replacement subtrees for the layout-188 palette-repair search."""
import argparse
from collections import Counter

from order3_case35_clique_matching import check_step, check_tree, initial
from order3_case35_palette_repair import palettes, read
from order3_case35_residual_receiver_colors import check


def replay(record, solver):
    idx, mask = record["index"], record["mask"]
    _, _, original, palette, clique = next(row for row in palettes() if row[0] == idx)
    graph, live = initial(idx, original, palette, mask)
    k = mask.bit_count()
    for step in dict(read("case35-fifth-matching-64.json.gz")[idx])[mask]:
        live, closed = check_step(graph, live, k, step)
        assert not closed
    leaves = Counter()
    closed = check_tree(graph, live, k, record["tree"], solver, leaves)
    solution = record["solution"]
    if solution is not None:
        assert not closed and check(original, clique, [int(v, 16) for v in solution]) == (13, 13)
    assert bool(leaves["SAT"]) == (solution is not None)
    print(idx, hex(mask), "excluded" if closed else "colored" if solution else "UNKNOWN",
          sorted(leaves.items()), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--mask", type=lambda value: int(value, 0))
    args = parser.parse_args()
    rows = read("case35-fifth-matching-subtrees-65.json.gz")
    assert len({(r["index"], r["mask"]) for r in rows}) == len(rows)
    selected = [row for row in rows if args.mask is None or row["mask"] == args.mask]
    if not selected:
        parser.error("no saved search tree matches the requested mask")
    for row in selected:
        replay(row, args.solver)
