"""Replay two successive physical-receiver optima on the OR(1,10) case-35 branch."""
from collections import Counter
from functools import cache
import gzip
from itertools import combinations_with_replacement
import json

from order3_case35_h19_masked_point_pairs import dominates, guard_unions, prefix_sources
from order3_case35_residual_receiver_colors import ALL, BASE, ROOT, check, remove_resolved, starting_graph


def read(name):
    return json.loads(gzip.decompress((ROOT / name).read_bytes()))


def split(w):
    mask = w >> 52
    return min(mask, ALL ^ mask)


def append_receiver(graph, prefix, w, z):
    prefix.extend((w, z, w & z))
    return remove_resolved(graph, w, z)


def check_layout(graph, entry):
    ij, kl, clique, palette = entry
    w, z = BASE[ij[0]] | BASE[ij[1]], BASE[kl[0]] | BASE[kl[1]]
    return w, z, check(remove_resolved(graph, w, z), int(clique, 16), [int(s, 16) for s in palette])


def census(graph, prefix, catalog, floor):
    cliques = [int(s, 16) for s in catalog]
    singleton = [1 << i for i in range(468)]
    for c in cliques:
        assert check(graph, c, singleton)[0] == floor

    @cache
    def blocked(mask):
        return any(not (c & mask) or not (c & ~mask) for c in cliques)

    guard = BASE[32]
    ordinary = set(prefix) | {w & guard for w in prefix}
    pins = set(guard_unions(prefix))
    possible = sorted(w for w in pins if not blocked(split(w)))
    def mates(w):
        return {a | b for a in (w, w & guard) for b in ordinary | {w, w & guard}}
    def survives(w, z):
        return not blocked(split(z)) and not any(
            dominates(v, w & z) for v in (w, z, w & guard, z & guard))
    independent = {(w, z) for w, z in combinations_with_replacement(possible, 2) if survives(w, z)}
    dependent = {(w, z) for w in possible for z in mates(w) if survives(w, z)}
    print("floor, columns, splits, independent/dependent totals, exceptional first columns,",
          "remaining dominance-escaping independent/dependent layouts:",
          floor, len(pins), len(set(map(split, pins))), len(pins)*(len(pins)+1)//2,
          sum(len(mates(w)) for w in pins), len(possible), len(independent), len(dependent))
    return set(possible), independent, dependent


def existing_operand(graph, prefix, record):
    ordinary = set(prefix) | {w & BASE[32] for w in prefix}
    cliques = [int(s,16) for s in record["cliques"]]
    singleton = [1 << i for i in range(468)]
    for c in cliques:
        assert check(graph, c, singleton)[0] >= record["floor"]
    assert all(any(not c & split(w) or not c & ~split(w) for c in cliques) for w in ordinary)
    w, c, colors = record["repeat"]
    w = int(w, 16)
    assert w in ordinary
    assert check(remove_resolved(graph, w, w), int(c,16), [int(s,16) for s in colors]) == (
        record["floor"], record["floor"])


def replay():
    prior = read("case35-h19-1-3-third-receiver-58.json.gz")
    data = read("case35-h19-1-10-receiver-bounds-59.json.gz")
    prefix = [*prefix_sources(), BASE[1] | BASE[10]]
    graph = starting_graph(True)
    for i, j, k, l in ((12,22,10,22), (4,11,8,11)):
        graph = append_receiver(graph, prefix, BASE[i] | BASE[j], BASE[k] | BASE[l])
    w, z, bounds = check_layout(graph, prior["attaining"])
    assert bounds == (25, 25)
    graph = append_receiver(graph, prefix, w, z)
    existing_operand(graph, prefix, data["fourthExisting"])
    assert not census(graph, prefix, data["fourth16"], 16)[0]
    w, z, bounds = check_layout(graph, data["fourth"])
    possible, independent, dependent = census(graph, prefix, data["fourth17"], 17)
    assert bounds == (16, 16) and possible == {w, z}
    assert independent == {tuple(sorted((w,z)))} and not dependent
    graph = append_receiver(graph, prefix, w, z)
    existing_operand(graph, prefix, data["fifthExisting"])
    assert not census(graph, prefix, data["fifth12"], 12)[0]
    possible, independent, dependent = census(graph, prefix, data["fifth13"], 13)
    rw, clique, colors = data["repeated"]
    rw = int(rw, 16)
    assert possible == {rw} and rw == BASE[16] | BASE[20]
    assert check(remove_resolved(graph, rw, rw), int(clique,16), [int(s,16) for s in colors]) == (12,12)
    assert not independent and not dependent
    w, z, bounds = check_layout(graph, data["fifth"])
    pins = set(guard_unions(prefix))
    assert bounds == (13, 13) and w in pins and z in pins
    assert not any(dominates(v,w&z) for v in (w,z,w&BASE[32],z&BASE[32]))
    print("Physical / dominance-escaping minima: fourth 16 / 16, fifth 12 / 13.")

    atlas = read("case35-h19-1-10-fifth-13-palette-59.json.gz")
    _, independent, dependent = census(graph, prefix, atlas["cliques"], 14)
    def key(pair):
        return tuple(sorted(map(split, pair)))
    expected = set(map(key, independent | dependent))
    bounds_by_key = {}
    statuses = Counter()
    for a,b,c,palette,status in atlas["rows"]:
        pair = (int(a,16), int(b,16))
        assert pair in expected and pair not in bounds_by_key
        residual = remove_resolved(graph, pair[0] << 52, pair[1] << 52)
        lo, hi = check(residual, int(c,16), [int(s,16) for s in palette])
        bounds_by_key[pair] = max(13,lo), hi
        statuses[status] += 1
    assert set(bounds_by_key) == expected
    def verdict(pair):
        lo, hi = bounds_by_key[pair]
        if hi == 13:
            return "attains 13"
        if lo > 13:
            return "excluded"
        return "open at 13"
    print("Projection bounds:", sorted(Counter(map(verdict,expected)).items()), "query outcomes:", sorted(statuses.items()))
    for kind, layouts in (("independent",independent), ("dependent",dependent)):
        print(kind, sorted(Counter(verdict(key(p)) for p in layouts).items()))


if __name__ == "__main__":
    replay()
