"""Check deletion certificates in the three anchored, full-mask receiver graphs."""
import argparse
import json
from pathlib import Path

from order3_case35_clique_matching import check_clique, check_step, initial, members, palettes, read

FULL = (1 << 13) - 1


def write_cnf(path, graph, residual, domains):
    ids = {}
    clauses = []
    for x in members(residual):
        choices = []
        for color in domains[x]:
            var = len(ids) + 1
            ids[x, color] = var
            choices.append(var)
            for y in members(graph[x] & residual & ((1 << x) - 1)):
                if (y, color) in ids:
                    clauses.append([-var, -ids[y, color]])
        # Picking any true literal at each vertex recovers a proper coloring.
        clauses.append(choices)
    with path.open("w") as stream:
        print("p cnf", len(ids), len(clauses), file=stream)
        for clause in clauses:
            print(*clause, 0, file=stream)


def replay(index, original, palette, record, dimacs=None):
    graph, live = initial(index, original, palette, FULL)
    for step in dict(read("case35-fifth-matching-64.json.gz")[index])[FULL]:
        live, closed = check_step(graph, live, 13, step)
        assert not closed
    anchor = int(record["anchor"], 16)
    check_clique(graph, live, anchor, 13)
    pins = list(members(anchor))
    residual = live & ~anchor

    # Pinning a full clique fixes a name for each color. Neighbors of its
    # j-th vertex cannot use color j even after we remove the anchor.
    domains = {x: [j for j, a in enumerate(pins) if not graph[x] >> a & 1]
               for x in members(residual)}
    for x, subset in record["steps"]:
        assert residual >> x & 1 and 0 < subset < 1 << len(domains[x])
        colors = {domains[x][j] for j in members(subset)}
        possible_blockers = [y for y in members(graph[x] & residual)
                             if colors.intersection(domains[y])]
        # One neighbor can block only its assigned color. At least one color
        # is available when this row is put back during reverse replay.
        assert len(possible_blockers) < len(colors)
        residual ^= 1 << x
    assert residual == int(record["residual"], 16)
    if dimacs is not None:
        write_cnf(dimacs / f"receiver-{index}.cnf", graph, residual, domains)
    return live.bit_count(), len(record["steps"]), residual.bit_count()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path)
    parser.add_argument("--dimacs", type=Path, help="existing directory for the three reduced CNFs")
    args = parser.parse_args()
    saved = json.loads(args.ledger.read_text())
    assert set(saved) == {"87", "188", "201"}
    for idx, _, original, palette, _ in palettes():
        print(idx, "initial / deletions beyond 13 pins / remaining",
              replay(idx, original, palette, saved[idx], args.dimacs))
