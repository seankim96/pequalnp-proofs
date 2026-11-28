"""Check 13-color contractions for the previously unresolved fifth receivers."""
import argparse
from collections import Counter
from hashlib import sha256

from order3_case35_fifth_palette_refinement import encoding, parent, read, regenerate, verify_rup
from order3_case35_fourth_fifth_receivers import append_receiver, census, check_layout, split
from order3_case35_h19_masked_point_pairs import prefix_sources
from order3_case35_residual_receiver_colors import BASE, check, members, remove_resolved, starting_graph
from order3_case35_receiver_fractional_colors import fold_rows


def check_clique(graph, live, mask, size):
    assert mask.bit_count() == size and mask & ~live == 0
    assert all((mask ^ (1 << v)) & ~graph[v] == 0 for v in members(mask))


def merge(graph, live, x, y):
    assert x != y and all(live >> v & 1 for v in (x, y))
    assert not graph[x] >> y & 1
    joined = (graph[x] | graph[y]) & live
    for v in members(joined):
        graph[v] = (graph[v] & ~(1 << x)) | (1 << y)
    graph[y] = joined
    graph[x] = 0
    return live ^ (1 << x)


def contract(graph, live, x, y, clique):
    """Both vertices see all twelve clique colors, so a 13-coloring identifies them."""
    check_clique(graph, live, clique, 12)
    assert clique & graph[x] & graph[y] == clique
    return merge(graph, live, x, y)


def folded(original):
    live, undo = fold_rows(original)
    return [m & live if live >> i & 1 else 0 for i, m in enumerate(original)], live, undo


def verify_tree(graph, live, node):
    """A vertex must match a nonneighbor in a 13-clique. Verify every such branch."""
    tag, *args = node
    if tag == "K":
        (mask,) = args
        check_clique(graph, live, int(mask, 16), 14)
    elif tag == "M":
        x, y, mask, child = args
        live = contract(graph, live, x, y, int(mask, 16))
        verify_tree(graph, live, child)
    else:
        assert tag == "B"
        x, mask, children = args
        clique = int(mask, 16)
        check_clique(graph, live, clique, 13)
        assert live >> x & 1 and not clique >> x & 1
        choices = members(clique & ~graph[x])
        for y, child in zip(choices, children, strict=True):
            branch = graph.copy()
            verify_tree(branch, merge(branch, live, x, y), child)


def equivalence_encoding(graph, live, cliques):
    """Equal-color variables obey transitivity and every 13-clique uses all colors."""
    from itertools import combinations
    rows = list(members(live))
    ids = {(a, b): i for i, (a, b) in enumerate(
        ((a, b) for a, b in combinations(rows, 2) if not graph[a] >> b & 1), start=1)}
    clauses = []
    for a, b, c in combinations(rows, 3):
        x, y, z = ids.get((a, b)), ids.get((b, c)), ids.get((a, c))
        for u, v, w in ((x, y, z), (y, z, x), (z, x, y)):
            if u and v:
                clauses.append([-u, -v, w] if w else [-u, -v])
    assert cliques
    for mask in cliques:
        check_clique(graph, live, mask, 13)
        for v in members(live & ~mask):
            clauses.append([ids[min(u, v), max(u, v)] for u in members(mask & ~graph[v])])
    return ids, clauses


def layout_totals(rows, bounds):
    prefix = [*prefix_sources(), BASE[1] | BASE[10]]
    graph = starting_graph(True)
    for i, j, k, l in ((12, 22, 10, 22), (4, 11, 8, 11)):
        graph = append_receiver(graph, prefix, BASE[i] | BASE[j], BASE[k] | BASE[l])
    third = read("case35-h19-1-3-third-receiver-58.json.gz")["attaining"]
    fourth = read("case35-h19-1-10-receiver-bounds-59.json.gz")["fourth"]
    for layout in (third, fourth):
        w, z, _ = check_layout(graph, layout)
        graph = append_receiver(graph, prefix, w, z)
    atlas = read("case35-h19-1-10-fifth-13-palette-59.json.gz")
    _, independent, dependent = census(graph, prefix, atlas["cliques"], 14)
    by_key = {(int(a, 16), int(b, 16)): bounds[i] for i, (a, b, *_) in enumerate(rows)}
    for name, layouts in (("independent", independent), ("dependent", dependent)):
        totals = Counter(by_key[tuple(sorted(map(split, pair)))] for pair in layouts)
        print(name, "physical layouts at the threshold:", sorted(totals.items()))


def replay(solver):
    g, rows = parent()
    previous = read("case35-fifth-palette-refinements-60.json.gz")
    records = read("case35-fifth-forced-colors-61.json.gz")
    open_ids = {i for i, row in previous.items() if len(row.get("colors", rows[int(i)][3])) == 14
                and all(k not in row for k in ("rup", "packing", "original_rup_sha256"))}
    assert set(records) == open_ids and len(open_ids) == 43
    counts = Counter()
    pending = []
    bounds = {}
    for i, row in enumerate(rows):
        rec = previous.get(str(i), {})
        upper = len(rec.get("colors", row[3]))
        bounds[i] = upper  # Every still-open entry is updated during the replay below.
    for idx, rec in sorted(records.items(), key=lambda item: int(item[0])):
        a, b, c, colors, _ = rows[int(idx)]
        original = remove_resolved(g, int(a, 16) << 52, int(b, 16) << 52)
        upper = previous[idx].get("colors", colors)
        assert check(original, int(c, 16), [int(v, 16) for v in upper])[1] == 14
        graph, live, _ = folded(original)
        for x, y, cl in rec["steps"]:
            live = contract(graph, live, x, y, int(cl, 16))
        bounds[int(idx)] = 14
        if "clique" in rec:
            check_clique(graph, live, int(rec["clique"], 16), 14)
            counts["14-clique after contractions"] += 1
        elif "tree" in rec:
            verify_tree(graph, live, rec["tree"])
            counts["branch refutation"] += 1
        elif "rup" in rec:
            r = rec["rup"]
            core = int(r.get("core", hex(live)), 16)
            assert core & ~live == 0
            live = core
            cliques = [int(v, 16) for v in r["cliques"]]
            if r.get("equivalence"):
                variables, clauses = equivalence_encoding(graph, live, cliques)
            else:
                variables, clauses = encoding(graph, live, cliques, True)
            body = r["body"].encode() if "body" in r else regenerate(solver, variables, clauses)
            assert sha256(body).hexdigest() == r["sha256"]
            verify_rup(clauses, body)
            counts["RUP refutation"] += 1
        elif "colors" in rec:
            assert check(original, int(c, 16), [int(v, 16) for v in rec["colors"]])[1] == 13
            counts["13-color partition"] += 1
            bounds[int(idx)] = 13
        else:
            pending.append(int(idx))
            bounds[int(idx)] = 0
    print("New exact classifications:", sorted(counts.items()))
    print("Open at 13:", pending)
    print("All projection bounds (0 = open):", sorted(Counter(bounds.values()).items()))
    layout_totals(rows, bounds)
    print("Initial contraction steps:", sum(len(r["steps"]) for r in records.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical", help="CaDiCaL from the pinned Lean toolchain")
    replay(parser.parse_args().solver)
