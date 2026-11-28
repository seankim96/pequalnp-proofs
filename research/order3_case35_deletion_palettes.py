"""Replay near-colorings on all 468 original vertices of three residual graphs.

An induced subgraph that needs 14 colors must contain both endpoints of
at least one monochromatic edge from each recorded partition.
"""
from order3_case35_fifth_palette_refinement import parent, read
from order3_case35_residual_receiver_colors import members, remove_resolved


def defects(graph, palette):
    covered = 0
    bad = []
    assert len(palette) == 13
    for mask in palette:
        assert mask and not (mask & covered)
        covered |= mask
        for x in members(mask):
            for y in members(graph[x] & mask & ((1 << x) - 1)):
                bad.append((y, x))
    assert covered == (1 << len(graph)) - 1
    return sorted(bad)


def min_deletions(edges):
    """Branch on an uncovered edge to find a smallest vertex cover."""
    if not edges:
        return ()
    return min(
        ((v,) + min_deletions([e for e in edges if v not in e]) for v in edges[0]),
        key=lambda cover: (len(cover), cover),
    )


def replay():
    base, rows = parent()
    for idx, record in read("case35-fifth-deletion-palettes-62.json.gz").items():
        a, b, clique_hex, *_ = rows[int(idx)]
        graph = remove_resolved(base, int(a, 16) << 52, int(b, 16) << 52)
        patterns = set()
        single = set()
        best = None
        for palette in record:
            bad = defects(graph, [int(mask, 16) for mask in palette])
            patterns.add(tuple(bad))
            cover = tuple(sorted(min_deletions(bad)))
            assert all(any(v in cover for v in edge) for edge in bad)
            if bad:
                single.update(v for v in bad[0] if all(v in edge for edge in bad))
            if best is None or (len(cover), cover) < (len(best), best):
                best = cover
        clique = int(clique_hex, 16)
        assert clique.bit_count() == 13
        assert all(not (clique ^ (1 << v)) & ~graph[v] for v in members(clique))
        assert not any(clique >> v & 1 for v in best)
        print(idx, "partitions", len(record), "distinct defect sets", len(patterns),
              "minimum bad edges", min(map(len, patterns)), "best deletion witness", best,
              "chromatic number after indicated deletion", 13, "single-row deletions", sorted(single))


if __name__ == "__main__":
    replay()
