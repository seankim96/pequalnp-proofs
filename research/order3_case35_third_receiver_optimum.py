"""Replay the third-receiver bounds after the case-35 OR(1,3) prefix."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
import gzip
import json

from order3_case35_h19_masked_point_pairs import dominates, guard_unions, prefix_sources
from order3_case35_receiver_fractional_colors import verify
from order3_case35_residual_receiver_colors import ALL, BASE, ROOT, check, remove_resolved, starting_graph


def read(name):
    return json.loads(gzip.decompress((ROOT / name).read_bytes()))


def split(column):
    mask = column >> 52
    return min(mask, ALL ^ mask)


def replay():
    ledger = read("case35-h19-1-3-third-receiver-58.json.gz")
    first = BASE[12] | BASE[22], BASE[10] | BASE[22]
    second = BASE[4] | BASE[11], BASE[8] | BASE[11]
    graph = remove_resolved(remove_resolved(starting_graph(True), *first), *second)
    previous = read("case35-h19-1-8-second-receiver-57.json.gz")["optimum39"]
    if sorted(map(split, second)) != sorted(split(int(w, 16)) for w in previous[:2]):
        raise ValueError("previous 39-color layout differs")
    if verify(graph, *previous[2:4]) != (39, 39):
        raise ValueError("parent coloring bound failed")

    prefix = [*prefix_sources(), BASE[1] | BASE[3]]
    for x, y in (first, second):
        prefix.extend([x, y, x & y])
    guard = BASE[32]
    ordinary = set(prefix) | {w & guard for w in prefix}
    pins = set(guard_unions(prefix))
    def dependent(w):
        return {a | b for a in (w, w & guard) for b in ordinary | {w, w & guard}}

    def useful(w, z):
        return not any(dominates(a, w & z) for a in (w, z, w & guard, z & guard))

    def raw(pair):
        i, j = pair
        return BASE[i] | BASE[j]

    def layout(entry):
        ij, kl, encoded, palette = entry
        w, z = raw(ij), raw(kl)
        if w not in pins or z not in pins or (w != z and not useful(w, z)):
            raise ValueError("invalid independent attaining operands")
        return check(remove_resolved(graph, w, z), int(encoded, 16), [int(k, 16) for k in palette])

    # A clique constant on one operand survives every choice for its mate.
    # A singleton partition is always proper, so check also validates the clique edges.
    singleton = [1 << i for i in range(468)]
    def screen(n):
        cliques = [int(c, 16) for c in ledger["cliques"][str(n)]]
        for c in cliques:
            if check(graph, c, singleton)[0] != n:
                raise ValueError("invalid screening clique")
        @cache
        def blocked(mask):
            return any(not c & mask or not c & ~mask for c in cliques)
        return blocked

    def survivors(n):
        blocked = screen(n)
        possible = sorted(w for w in pins if not blocked(split(w)))
        layouts = {"independent": Counter(), "dependent": Counter()}
        def visit(kind, w, z):
            if useful(w, z) and not blocked(split(z)):
                key = tuple(sorted([split(w), split(z)]))
                layouts[kind][key] += 1
        for w, z in combinations_with_replacement(possible, 2):
            visit("independent", w, z)
        for w in possible:
            for z in dependent(w):
                visit("dependent", w, z)
        return possible, layouts

    screen21 = screen(21)
    if any(not screen21(split(w)) for w in pins):
        raise ValueError("a first operand escapes the universal 21-color bound")
    if layout(ledger["repeated"])[1] != 21 or layout(ledger["attaining"]) != (25, 25):
        raise ValueError("attaining colorings failed")
    if layout(ledger["alternate"]) != (26, 26):
        raise ValueError("alternate layout changed")
    possible, below25 = survivors(25)
    if any(below25.values()):
        raise ValueError("a dominance-escaping layout survived the 25-color screen")
    print("First columns and negative splits:", len(pins), len(set(map(split, pins))))
    print("Independent and dependent layouts:", len(pins)*(len(pins)+1)//2, sum(len(dependent(w)) for w in pins))
    print("Minimum colors, free / physical / dominance-escaping: 20 / 21 / 25.")
    print("Unscreened first columns at threshold 25:", len(possible))

    possible, at25 = survivors(26)
    needed = set().union(*at25.values())
    classified = {}
    for a, b, old, delta, _ in ledger["atlas"]:
        key = int(a, 16), int(b, 16)
        if key not in needed or key in classified:
            raise ValueError("unexpected atlas row")
        gr = remove_resolved(graph, key[0] << 52, key[1] << 52)
        lower, upper = verify(gr, old, delta)
        classified[key] = (max(25, lower), upper)
    if needed != set(classified):
        raise ValueError("missing atlas rows")
    if any(lo != hi or lo not in (25, 26) for lo, hi in classified.values()):
        raise ValueError("the ten projection thresholds were not fully resolved")
    print("Exact projection thresholds:", sorted(Counter(classified.values()).items()))
    for kind, counts in at25.items():
        exact = sum(count for key,count in counts.items() if classified[key][1] == 25)
        unknown = sum(count for key,count in counts.items() if classified[key][0] <= 25 < classified[key][1])
        print(kind, "optimal layouts:", exact, "unresolved at 25:", unknown)
    print("Threshold-26 first columns:", len(possible), "residual projections:", len(needed))


if __name__ == "__main__":
    replay()
