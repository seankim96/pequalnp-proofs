"""Replay the second-receiver color bounds with OR(1,8) as the third ordinary gate."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
import gzip
import json

from order3_case35_h19_masked_point_pairs import dominates, guard_unions, prefix_sources
from order3_case35_receiver_fractional_colors import verify
from order3_case35_residual_receiver_colors import ALL, BASE, ROOT, check, remove_resolved, starting_graph


def replay():
    data = json.loads(gzip.decompress((ROOT / "case35-h19-1-8-second-receiver-57.json.gz").read_bytes()))
    x, y = BASE[12] | BASE[22], BASE[10] | BASE[22]
    graph = remove_resolved(starting_graph(True), x, y)
    prefix = [*prefix_sources(), BASE[1] | BASE[8], x, y, x & y]
    guard = BASE[32]
    ordinary = set(prefix) | {w & guard for w in prefix}
    pins = guard_unions(prefix)
    catalog = [int(c, 16) for c in data["cliques39"]]
    singleton_colors = [1 << i for i in range(468)]
    for clique in catalog:
        if check(graph, clique, singleton_colors)[0] != 39:
            raise ValueError("incorrect fiber clique")

    def dependent(w):
        return {a | b for a in (w, w & guard) for b in ordinary | {w, w & guard}}

    def split(w):
        mask = w >> 52
        return min(mask, ALL ^ mask)

    @cache
    def blocked(mask):
        return any(not c & mask or not c & ~mask for c in catalog)

    def escapes(w, z):
        return not any(dominates(v, w & z) for v in (w, z, w & guard, z & guard))

    eligible = {w for w in pins if not blocked(split(w))}
    exact = set()
    for a, b, c, cs in data["identical"]:
        i, j, mode = a
        if a != b or mode:
            raise ValueError("expected repeated raw operand")
        w = prefix[i] | prefix[j]
        lo, hi = check(remove_resolved(graph, w, w), int(c, 16), [int(v, 16) for v in cs])
        if (lo, hi) != (38, 38):
            raise ValueError("incorrect 38-color witness")
        # All pairs of vertices in this clique agree on the chosen pin,
        # hence the same lower bound holds for every other partner.
        mask = w >> 52
        if int(c, 16) & mask and int(c, 16) & ~mask:
            raise ValueError("lower bound depends on the mate")
        exact.add(w)
    if exact != eligible:
        raise ValueError("incomplete pin census")
    crossed = (prefix[11] | prefix[14], prefix[8] | prefix[18])
    crosskey = sorted(map(split, crossed))
    residual = remove_resolved(graph, *crossed)
    if verify(residual, *data["crossed"]) != (40, 40):
        raise ValueError("crossed receiver threshold changed")
    # Complementing either operand and swapping both operands preserve the
    # residual edge relation, so one crossed certificate suffices.
    n_cross = 0
    for w in eligible:
        for z in eligible | dependent(w):
            if escapes(w, z) and not blocked(split(z)):
                if sorted((split(w), split(z))) != crosskey:
                    raise ValueError("unresolved second receiver")
                n_cross += 1
    w, z, old, delta = data["optimum39"]
    w, z = int(w, 16), int(z, 16)
    if w not in pins or z not in set(pins) | dependent(w) or not escapes(w, z):
        raise ValueError("invalid attaining layout")
    if verify(remove_resolved(graph, w, z), old, delta) != (39, 39):
        raise ValueError("39-color witness failed")
    def formula(word, sources):
        opts = [(i, mask, (v & guard) if mask else v) for i,v in enumerate(sources) for mask in (0,1)]
        return next((i, j, m, n) for (i,m,a),(j,n,b) in combinations_with_replacement(opts,2) if a | b == word)
    print("First ORs, negative splits, 38-color first ORs:", len(pins), len({split(w) for w in pins}),len(eligible))
    print("Independent and dependent layouts:", len(pins)*(len(pins)+1)//2, sum(len(dependent(w)) for w in pins))
    print("Optimal colors: 38 overall, 39 escaping dominance, 40 crossed.")
    print("Oriented crossed survivors:", n_cross, "39-color ORs (input,input,mask,mask):", formula(w,prefix), formula(z,[*prefix,w]))

    atlas = json.loads(gzip.decompress((ROOT / "case35-h19-1-8-optimal-39-layouts-57.json.gz").read_bytes()))
    cliques = [int(c, 16) for c in atlas["cliques"]]
    for clique in cliques:
        if check(graph, clique, singleton_colors)[0] != 40:
            raise ValueError("incorrect 40-clique")
    @cache
    def forces40(mask):
        return any(not c & mask or not c & ~mask for c in cliques)

    outcomes = {}
    for a, b, old, delta in atlas["pairs"]:
        a, b = int(a, 16), int(b, 16)
        lo, hi = verify(remove_resolved(graph, a << 52, b << 52), old, delta)
        if not (lo == hi == 39 or lo >= 40) or (a, b) in outcomes:
            raise ValueError("unverified threshold or duplicate certificate")
        outcomes[a,b] = hi == 39
    hits, seen = Counter(), set()
    def visit(kind, a, b):
        if escapes(a, b) and not forces40(split(b)):
            key = tuple(sorted((split(a), split(b))))
            seen.add(key)
            hits[kind] += outcomes[key]
    possible = [a for a in pins if not forces40(split(a))]
    for a,b in combinations_with_replacement(possible, 2):
        visit("independent", a, b)
    for a in possible:
        for b in dependent(a):
            visit("dependent", a, b)
    if seen != set(outcomes):
        raise ValueError("unused pair certificate")
    print("Exactly 39 colors among layouts escaping dominance:", dict(hits), "checked projections:", len(seen))


if __name__ == "__main__":
    replay()
