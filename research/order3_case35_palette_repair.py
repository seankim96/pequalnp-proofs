"""Check frozen color classes, induced clique obstructions, and local coloring refutations."""
import argparse
from collections import Counter
from hashlib import sha256
from order3_case35_deletion_palettes import defects
from order3_case35_forced_colors import check_clique, merge
from order3_case35_fifth_palette_refinement import parent, read, regenerate, verify_rup
from order3_case35_residual_receiver_colors import check, members, remove_resolved


def palettes():
    base, rows = parent()
    saved = read("case35-fifth-deletion-palettes-62.json.gz")
    records = read("case35-fifth-palette-repair-63.json.gz")
    assert set(records) == {"87", "188", "201"}
    for idx, record in records.items():
        a, b, clique, *_ = rows[int(idx)]
        graph = remove_resolved(base, int(a, 16) << 52, int(b, 16) << 52)
        palette = [int(v, 16) for v in saved[idx][record["index"]]]
        yield idx, record, graph, palette, int(clique, 16)


def masks_left(graph, palette, record):
    bad = defects(graph, palette)
    required = sum(1 << j for j, group in enumerate(palette)
                   if any(group >> x & 1 for x, _ in bad))
    remaining = {m for m in range(1 << 13) if m & required == required}
    for value in record["cliques"]:
        clique = int(value, 16)
        assert 0 < clique < 1 << len(graph)
        assert all(not (clique ^ (1 << v)) & ~graph[v] for v in members(clique))
        counts = [(clique & group).bit_count() for group in palette]
        remaining = {m for m in remaining if sum(counts[j] for j in members(m)) <= m.bit_count()}
    return remaining


def encoding(graph, palette, mask, anchor):
    """Delete low-degree vertices and fix distinct colors on a verified clique."""
    live = sum(palette[j] for j in members(mask))
    assert not anchor & ~live and anchor.bit_count() <= mask.bit_count()
    assert all(not (anchor ^ (1 << v)) & ~graph[v] for v in members(anchor))
    k = mask.bit_count()
    peeled = []
    while True:
        removable = [v for v in members(live & ~anchor) if (graph[v] & live).bit_count() < k]
        if not removable:
            break
        for v in removable:
            peeled.append(v)
            live ^= 1 << v
    pins = list(members(anchor))
    ids = {}
    clauses = []
    for v in members(live):
        choices = [pins.index(v)] if v in pins else [
            j for j in range(k) if j >= len(pins) or not graph[v] >> pins[j] & 1]
        for j in choices:
            ids[v, j] = len(ids) + 1
        clauses.append([ids[v, j] for j in choices])
        for u in members(graph[v] & live & ((1 << v) - 1)):
            clauses.extend([-ids[v, j], -ids[u, j]] for j in choices if (u, j) in ids)
    return ids, clauses, peeled


def replay(solver):
    for idx, record, graph, palette, clique in palettes():
        remaining = masks_left(graph, palette, record)
        initial = len(remaining)
        for mask, anchor, proof in record.get("rup", []):
            assert 0 < mask < (1 << len(palette))
            _, clauses, _ = encoding(graph, palette, mask, int(anchor, 16))
            verify_rup(clauses, proof.encode())
            remaining = {m for m in remaining if m & mask != m}
        for mask, steps, final_rows, proof in record.get("contractions", []):
            assert 0 < mask < (1 << len(palette))
            live = sum(palette[j] for j in members(mask))
            restricted = [g & live for g in graph]
            k = mask.bit_count()
            for x, y, rows in steps:
                assert len(set(rows)) == len(rows) and all(0 <= v < len(graph) for v in rows)
                witness = sum(1 << v for v in rows)
                check_clique(restricted, live, witness, k - 1)
                assert witness & restricted[x] & restricted[y] == witness
                live = merge(restricted, live, x, y)
            assert len(final_rows) == len(set(final_rows))
            assert all(0 <= v < len(graph) for v in final_rows)
            witness = sum(1 << v for v in final_rows)
            check_clique(restricted, live, witness, len(final_rows))
            if proof is None:
                assert len(final_rows) > k
            else:
                reduced = [neighbors & live for neighbors in restricted]
                ids, clauses, _ = encoding(reduced, palette, mask, witness)
                if isinstance(proof, str):
                    body = proof.encode()
                else:
                    body = regenerate(solver, ids, clauses)
                    assert sha256(body).hexdigest() == proof["sha256"]
                verify_rup(clauses, body)
            remaining = {m for m in remaining if m & mask != m}
        if "solution" in record:
            assert check(graph, clique, [int(v, 16) for v in record["solution"]]) == (13, 13)
        print(idx, "after cliques", initial, "remaining", len(remaining),
              "by free classes", sorted(Counter(m.bit_count() for m in remaining).items()),
              "full 13-coloring", "solution" in record)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical")
    replay(parser.parse_args().solver)
