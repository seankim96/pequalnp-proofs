"""Replay Hall palette certificates and split 13-color queries on three residual layouts."""
import argparse
from collections import Counter
from hashlib import sha256
from order3_case35_forced_colors import check_clique, contract, folded
from order3_case35_fifth_palette_refinement import parent, read, regenerate, verify_rup
from order3_case35_residual_receiver_colors import check, members, remove_resolved

PALETTE = (1 << 13) - 1


def hall_step(graph, live, domains, clique):
    check_clique(graph, live, clique, clique.bit_count())
    assert clique
    colors = 0
    common = live
    for v in members(clique):
        colors |= domains[v]
        common &= graph[v]
    assert colors.bit_count() <= clique.bit_count()
    if colors.bit_count() < clique.bit_count():
        return False
    for v in members(common):
        domains[v] &= ~colors
    return True


def cnf(graph, live, domains, masks):
    variables = {}
    clauses = []
    for v in members(live):
        choices = []
        for j in members(domains[v]):
            variables[v, j] = len(variables) + 1
            choices.append(variables[v, j])
        clauses.append(choices)
        clauses.extend([-a, -b] for i, a in enumerate(choices) for b in choices[:i])
    for v in members(live):
        for u in members(graph[v] & live & ((1 << v) - 1)):
            for j in members(domains[v] & domains[u]):
                clauses.append([-variables[v, j], -variables[u, j]])
    for mask in masks:
        check_clique(graph, live, mask, 13)
        for j in range(13):
            clauses.append([variables[v, j] for v in members(mask) if (v, j) in variables])
    return variables, clauses


def walk(graph, live, domains, node, cliques, solver, counts):
    for i, value in enumerate(node["steps"]):
        if not hall_step(graph, live, domains, int(value, 16)):
            assert i + 1 == len(node["steps"]) and node["verdict"] == "HALL"
            counts["HALL"] += 1
            return True
    if "row" in node:
        v = node["row"]
        assert live >> v & 1 and domains[v].bit_count() >= 2
        assert set(map(int, node["children"])) == set(members(domains[v]))
        closed = True
        for j, child in node["children"].items():
            d = domains.copy()
            d[v] = 1 << int(j)
            if not walk(graph, live, d, child, cliques, solver, counts):
                closed = False
        return closed
    verdict = node["verdict"]
    if verdict == "RUP":
        variables, clauses = cnf(graph, live, domains, cliques)
        body = node["body"].encode() if "body" in node else regenerate(solver, variables, clauses)
        assert sha256(body).hexdigest() == node["sha256"]
        verify_rup(clauses, body)
    elif verdict == "EMPTY":
        assert any(domains[v] == 0 for v in members(live))
    else:
        assert verdict in ("UNKNOWN", "UNVERIFIED_UNSAT", "SAT")
    counts[verdict] += 1
    return verdict in ("RUP", "EMPTY")


def replay(solver):
    base, rows = parent()
    prev = read("case35-fifth-forced-colors-61.json.gz")
    current = read("case35-fifth-hall-cubes-62.json.gz")
    assert set(current) == {"87", "188", "201"}
    for idx, record in current.items():
        a, b, clique, _, _ = rows[int(idx)]
        original = remove_resolved(base, int(a, 16) << 52, int(b, 16) << 52)
        graph, live, _ = folded(original)
        for x, y, mask in prev[idx]["steps"]:
            live = contract(graph, live, x, y, int(mask, 16))
        anchor = int(record["anchor"], 16)
        check_clique(graph, live, anchor, 13)
        domains = [PALETTE] * len(graph)
        for j, v in enumerate(members(anchor)):
            domains[v] = 1 << j
        counts = Counter()
        closed = walk(graph, live, domains, record["root"],
                      [int(m, 16) for m in record["cliques"]], solver, counts)
        result = "14" if closed else "13..14"
        if "colors" in record:
            assert not closed
            assert check(original, int(clique, 16), [int(m, 16) for m in record["colors"]])[1] == 13
            result = "13"
        print(idx, result, sorted(counts.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical")
    replay(parser.parse_args().solver)
