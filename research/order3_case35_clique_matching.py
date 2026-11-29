"""Replay perfect-matching constraints between full cliques in receiver graphs."""
import argparse
from collections import Counter
from hashlib import sha256
from order3_case35_fifth_palette_refinement import regenerate, verify_rup
from order3_case35_residual_receiver_colors import check
from order3_case35_forced_colors import check_clique, contract, folded, merge
from order3_case35_palette_links import apply_record
from order3_case35_palette_repair import masks_left, palettes, read
from order3_case35_residual_receiver_colors import members


def initial(idx, graph, palette, mask):
    if mask == 8191:
        graph, live, _ = folded(graph)
        for x, y, witness in read("case35-fifth-forced-colors-61.json.gz")[idx]["steps"]:
            live = contract(graph, live, x, y, int(witness, 16))
        for record in read("case35-fifth-link-inferences-62.json.gz")[idx]:
            live, closed = apply_record(graph, live, record)
            assert not closed
    else:
        live = sum(palette[j] for j in members(mask))
        graph = [row & live for row in graph]
    return graph, live


def matching(domains):
    """Assign a different column to each row by augmenting paths."""
    owner = {}

    def assign(i, seen):
        for j in members(domains[i]):
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or assign(owner[j], seen):
                owner[j] = i
                return True
        return False

    return all(assign(i, set()) for i in range(len(domains)))


def check_step(graph, live, k, record):
    tag, *fields = record
    if tag == "K":
        assert len(fields) > k
        check_clique(graph, live, sum(1 << v for v in set(fields)), len(fields))
        return live, True
    start = {"X": 0, "M": 2, "E": 1}[tag]
    left = fields[start:start+k]
    right = fields[start+k:start+2*k]
    if tag != "E":
        assert len(fields) == start + 2 * k
    for side in (left, right):
        assert len(side) == k and len(set(side)) == k
        check_clique(graph, live, sum(1 << v for v in side), k)
    domains = [sum(1 << j for j, w in enumerate(right) if not graph[v] >> w & 1)
               for v in left]
    if tag == "X":
        assert not matching(domains)
        return live, True
    assert matching(domains)
    if tag == "M":
        x, y = fields[:2]
        i, j = left.index(x), right.index(y)
        domains[i] &= ~(1 << j)
        assert not matching(domains)
        return merge(graph, live, x, y), False
    pairs = fields[start+2*k:]
    assert fields[0] > 0 and len(pairs) == fields[0] * 2
    for x, y in zip(pairs[::2], pairs[1::2]):
        assert x != y and not graph[x] >> y & 1
        probe = domains.copy()
        probe[left.index(x)] &= 1 << right.index(y)
        assert not matching(probe)
        graph[x] |= 1 << y
        graph[y] |= 1 << x
    return live, False


def previous_masks(graph, palette, record):
    rem = masks_left(graph, palette, record)
    for mask, *_ in record["rup"] + record["contractions"]:
        rem = {m for m in rem if m & mask != m}
    return rem


def replay(solver):
    records = read("case35-fifth-matching-64.json.gz")
    assert set(records) == {"87", "188", "201"}
    extras = read("case35-fifth-matching-sat-64.json.gz")
    trees = {}
    for tree in read("case35-fifth-matching-tree-64.json.gz"):
        key = (tree["index"], tree["mask"])
        assert key not in trees and key[0] in records and key[1] in dict(records[key[0]])
        trees[key] = tree
    for idx, prior, original, palette, lower_clique in palettes():
        extra = {entry[0]: entry[1:] for entry in extras[idx]["out"]}
        solution = False
        totals = Counter()
        assert extra.keys() <= {mask for mask, _ in records[idx]}
        remaining = previous_masks(original, palette, prior)
        for mask, steps in records[idx]:
            graph, live = initial(idx, original, palette, mask)
            closed = False
            for step in steps:
                assert not closed
                live, closed = check_step(graph, live, mask.bit_count(), step)
            totals.update(step[0] for step in steps)
            if mask in extra:
                assert not closed
                tag, *args = extra[mask]
                if tag == "SAT":
                    assert check(original, lower_clique, [int(x, 16) for x in args[0]]) == (13, 13)
                    solution = True
                elif tag == "K":
                    witness = int(args[0], 16)
                    assert witness.bit_count() > mask.bit_count()
                    check_clique(graph, live, witness, witness.bit_count())
                    closed = True
                else:
                    assert tag == "R"
                    cliques = [int(x, 16) for x in args[0]]
                    ids, clauses = color_encoding(graph, live, cliques, mask.bit_count())
                    proof = args[1]
                    if isinstance(proof, dict):
                        body = regenerate(solver, ids, clauses)
                        assert sha256(body).hexdigest() == proof["sha256"]
                    else:
                        body = proof.encode()
                    verify_rup(clauses, body)
                    closed = True
                totals[tag + "-followup"] += 1
            if (idx, mask) in trees:
                tree = trees[idx, mask]
                leaves = Counter()
                tree_closed = check_tree(graph.copy(), live, mask.bit_count(), tree["tree"], solver, leaves)
                if tree["solution"] is not None:
                    assert not tree_closed
                    assert check(original, lower_clique, [int(x, 16) for x in tree["solution"]]) == (13, 13)
                    solution = True
                closed = closed or tree_closed
                print(idx, hex(mask), "branch tree", tree_closed, sorted(leaves.items()))
            if closed:
                remaining = {m for m in remaining if m & mask != m}
            if mask == 8191:
                print(idx, "global", closed, "steps", Counter(s[0] for s in steps),
                      "added edges", sum(s[1] for s in steps if s[0] == "E"),
                      "remaining rows", live.bit_count())
        assert not solution or 8191 in remaining
        print(idx, "steps", sorted(totals.items()), "proper 13-coloring", solution)
        print(idx, "remaining masks", len(remaining),
              sorted(Counter(m.bit_count() for m in remaining).items()))


def color_encoding(graph, live, cliques, k):
    """Anchor one clique and require every full clique to see every color."""
    for q in cliques:
        check_clique(graph, live, q, k)
    anchor = list(members(cliques[0]))
    ids = {}
    clauses = []
    for v in members(live):
        allowed = ([anchor.index(v)] if v in anchor else
                   [j for j, u in enumerate(anchor) if not graph[v] >> u & 1])
        row = []
        for j in allowed:
            ids[v, j] = len(ids) + 1
            row.append(ids[v, j])
            for u in members(graph[v] & live & ((1 << v) - 1)):
                if (u, j) in ids:
                    clauses.append([-ids[u, j], -ids[v, j]])
        clauses.append(row)
        clauses.extend([-a, -b] for i, a in enumerate(row) for b in row[:i])
    for q in cliques:
        vertices = list(members(q))
        for j in range(k):
            clauses.append([ids[u, j] for u in vertices if (u, j) in ids])
    return ids, clauses


def check_tree(graph, live, k, node, solver, leaves):
    closed = False
    for step in node["steps"]:
        assert not closed
        live, closed = check_step(graph, live, k, step)
    if closed:
        assert node["verdict"] == "MATCH"
        leaves["MATCH"] += 1
        return True
    if "row" in node:
        v = node["row"]
        q = int(node["clique"], 16)
        check_clique(graph, live, q, k)
        assert live >> v & 1 and not q >> v & 1
        candidates = set(members(q & ~graph[v]))
        assert set(map(int, node["children"])) == candidates
        results = []
        for u in candidates:
            child = graph.copy()
            remaining = merge(child, live, v, u)
            results.append(check_tree(child, remaining, k, node["children"][str(u)], solver, leaves))
        return all(results)
    verdict = node["verdict"]
    assert verdict in ("RUP", "UNKNOWN", "SAT")
    leaves[verdict] += 1
    if verdict != "RUP":
        return False
    ids, clauses = color_encoding(graph, live, [int(q, 16) for q in node["cliques"]], k)
    body = regenerate(solver, ids, clauses)
    assert sha256(body).hexdigest() == node["digest"]
    verify_rup(clauses, body)
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical")
    replay(parser.parse_args().solver)
