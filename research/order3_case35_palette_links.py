"""Check equality and inequality inferences on the links of partially pinned 13-cliques."""
from collections import Counter
from order3_case35_forced_colors import check_clique, contract, folded, merge
from order3_case35_fifth_palette_refinement import parent, read
from order3_case35_residual_receiver_colors import members, remove_resolved


def feasible(graph, link, pins, pair, relation):
    """Exhaustive list coloring, with unit propagation and fixed names on the pins."""
    vertices = list(members(link))
    index = {v: j for j, v in enumerate(vertices)}
    neighbors = [[index[u] for u in members(graph[v] & link)] for v in vertices]
    domains = [(1 << pins.bit_count()) - 1] * len(vertices)
    for color, v in enumerate(members(pins)):
        domains[index[v]] = 1 << color
    if pair:
        a, b = map(index.__getitem__, pair)
        if relation == "different":
            neighbors[a].append(b)
            neighbors[b].append(a)

    def search(d):
        while True:
            old = tuple(d)
            if pair and relation == "same":
                d[a] = d[b] = d[a] & d[b]
            for v, mask in enumerate(d):
                if not mask:
                    return False
                if mask.bit_count() == 1:
                    for u in neighbors[v]:
                        d[u] &= ~mask
            if old == tuple(d):
                break
        uncertain = [v for v, mask in enumerate(d) if mask.bit_count() > 1]
        if not uncertain:
            return True
        v = min(uncertain, key=lambda u: (d[u].bit_count(), -len(neighbors[u])))
        for color in members(d[v]):
            child = d.copy()
            child[v] = 1 << color
            if search(child):
                return True
        return False

    return search(domains)


def apply_record(graph, live, record):
    tag, *args = record
    if tag == "K":
        check_clique(graph, live, int(args[0], 16), 14)
        return live, True
    anchor, pins = (int(v, 16) for v in args[:2])
    assert not anchor & pins
    check_clique(graph, live, anchor | pins, 13)
    link = live
    for v in members(anchor):
        link &= graph[v]
    assert not pins & ~link
    if tag == "X":
        assert not feasible(graph, link, pins, (), None)
        return live, True
    assert tag in ("E", "M") and len(args) == 4
    x, y = pair = list(map(int, args[2:]))
    assert x != y and all(link >> v & 1 for v in pair) and not graph[x] >> y & 1
    assert not feasible(graph, link, pins, pair, "same" if tag == "E" else "different")
    if tag == "M":
        return merge(graph, live, x, y), False
    graph[x] |= 1 << y
    graph[y] |= 1 << x
    return live, False


def replay():
    base, rows = parent()
    previous = read("case35-fifth-forced-colors-61.json.gz")
    records = read("case35-fifth-link-inferences-62.json.gz")
    assert set(records) == {"87", "188", "201"}
    for i, steps in records.items():
        a, b, *_ = rows[int(i)]
        graph, live, _ = folded(remove_resolved(base, int(a, 16) << 52, int(b, 16) << 52))
        for x, y, mask in previous[i]["steps"]:
            live = contract(graph, live, x, y, int(mask, 16))
        closed = False
        for record in steps:
            assert not closed
            live, closed = apply_record(graph, live, record)
        print(i, sorted(Counter(step[0] for step in steps).items()), "closed", closed)


if __name__ == "__main__":
    replay()
