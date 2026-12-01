"""Certify the maximum number of pairwise-compatible negative packing rows of one pool."""
from functools import lru_cache
import argparse
import gzip
import json
from pathlib import Path

from scipy.sparse.csgraph import connected_components

from order3_case35_colored_trace import witness_graph
from order3_case35_h19_or4_44 import prune_sources
from order3_case35_h19_zero_twelve_certificates import BASE, POS, packing
from order3_case35_h19_and_or_and import check_record, repeated_weight
from order3_case35_h19_operand_traces import min_or_weight


def maximum_clique(neighbors):
    best = []

    def extend(chosen, possible):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen
        while len(chosen) + len(possible) > len(best):
            v = possible.pop()
            extend(chosen + [v], [u for u in possible if u in neighbors[v]])

    extend([], sorted(neighbors, key=lambda v: (len(neighbors[v]), v)))
    return best


def color(neighbors, limit):
    classes = []
    remaining = set(neighbors)

    def extend():
        if not remaining:
            return True
        # Select the vertex for which the most existing colors are forbidden.
        def priority(v):
            return (sum(not c.isdisjoint(neighbors[v]) for c in classes), len(neighbors[v]), -v)

        v = max(remaining, key=priority)
        remaining.remove(v)
        for c in classes:
            if c.isdisjoint(neighbors[v]):
                c.add(v)
                if extend():
                    return True
                c.remove(v)
        if len(classes) < limit:
            classes.append({v})
            if extend():
                return True
            classes.pop()
        remaining.add(v)
        return False

    return [sorted(c) for c in classes] if extend() else None


def check(flags, rows, colors):
    # The clique gives a lower bound and the color partition gives an upper bound.
    if sorted(v for c in colors for v in c) != list(range(len(flags))):
        raise ValueError("color classes do not partition the negative rows")
    if len(rows) != len(set(rows)) or any(not flags[v, u] for i, v in enumerate(rows) for u in rows[:i]):
        raise ValueError("the proposed packing contains an incompatible pair")
    if any(flags[v, u] for c in colors for i, v in enumerate(c) for u in c[:i]):
        raise ValueError("a color class contains compatible rows")


def width_profile(flags, weights):
    """Best total packing width and attaining rows at each feasible cardinality."""
    count, component = connected_components(flags == 0)
    profile = [(0, ())]
    for group in range(count):
        vs = [i for i, c in enumerate(component) if c == group]
        bad = [sum(1 << j for j, u in enumerate(vs) if i != j and not flags[v, u])
               for i, v in enumerate(vs)]

        @lru_cache(None)
        def best(mask):
            if mask == 0:
                return ((0, ()),)
            i = (mask & -mask).bit_length() - 1
            rest = mask ^ (1 << i)
            without = list(best(rest))
            for k, (value, rows) in enumerate(best(rest & ~bad[i]), start=1):
                candidate = (value + weights[vs[i]], (*rows, vs[i]))
                if k == len(without):
                    without.append(candidate)
                elif candidate[0] > without[k][0]:
                    without[k] = candidate
            return tuple(without)

        local = best((1 << len(vs)) - 1)
        best.cache_clear()
        merged = [(-1, ())] * (len(profile) + len(local) - 1)
        for i, (w, rows) in enumerate(profile):
            for j, (v, extra) in enumerate(local):
                if w + v > merged[i + j][0]:
                    merged[i + j] = w + v, rows + extra
        profile = merged
    return profile


def short_packings(record, pool, flags, colors):
    if record[3] is None or record[3][2] != 4:
        raise ValueError("short-mode replay requires a checked exceptional-port limit of four")
    a, p = (int(x, 16) for x in record[:2])
    check_record((a, p, record[2], record[3]))
    packs = [packing(tuple(sorted({v & POS for v in pool
                                  if not v >> (52 + j) & 1 and (v & POS).bit_count() > 1})))
             for j in range(468)]
    weights = list(map(len, packs))
    profile = width_profile(flags, weights)
    # A clique takes at most one row from each color, even when row widths vary.
    maxima = sorted((max(weights[j] for j in c) for c in colors), reverse=True)
    if len(profile) - 1 != len(colors):
        raise ValueError("clique capacity disagrees with the checked color bound")
    floors = []
    for k in range(97, min(len(profile), 129)):
        width, rows = profile[k]
        trace = 2 * min(repeated_weight(k), min_or_weight(k, 2))
        floor = (width + trace + k - 1) // k - 1
        color_bound = sum(maxima[:k])
        if width > color_bound:
            raise ValueError("reported width exceeds the color certificate")
        floor_cap = (color_bound + trace + k - 1) // k - 1
        floors.append((floor, k))
        print("k / maximum width / color bound / trace / floor / floor cap",
              k, width, color_bound, trace, floor, floor_cap)
    # Replay the best floor with the fewest rows. The finite optimization
    # concerns this specific packing rule and exceptional-port limit.
    floor, k = max(floors, key=lambda fk: (fk[0], -fk[1]))
    rows = profile[k][1]
    cert = dict(record[2], packs=[[j, packs[j]] for j in rows])
    result = check_record((a, p, cert, record[3]))[-1]
    if result != floor:
        raise ValueError("optimized floor disagrees with integer certificate replay")
    print("best replayed floor / least rows attaining it", floor, k)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path)
    parser.add_argument("line", type=int, help="one-based certificate index")
    parser.add_argument("--output", type=Path, help="write independently replayable witnesses")
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--short-profile", action="store_true", help="optimize the checked short-packing floor")
    args = parser.parse_args()
    with gzip.open(args.ledger, "rt") as stream:
        record = next(json.loads(line) for i, line in enumerate(stream, 1) if i == args.line)
    a, p = (int(x, 16) for x in record[:2])
    pool = prune_sources([*BASE, a, p])
    flags = witness_graph(pool)
    if args.replay:
        data = json.loads(args.replay.read_text())
        rows, colors = data["rows"], data["colors"]
    else:
        # Distinct conflict components can concatenate their cliques. Every cross
        # pair is compatible, so their color palettes must also be disjoint.
        count, component = connected_components(flags == 0)
        rows, colors = [], []
        for group in range(count):
            vs = [v for v, g in enumerate(component) if g == group]
            neighbors = {v: {u for u in vs if v != u and flags[v, u]} for v in vs}
            clique = maximum_clique(neighbors)
            rows.extend(clique)
            for limit in range(len(clique), len(vs) + 1):
                palette = color(neighbors, limit)
                if palette is not None:
                    colors.extend(palette)
                    break
    check(flags, rows, colors)
    print("packing clique / color upper bound", len(rows), len(colors))
    if args.short_profile:
        short_packings(record, pool, flags, colors)
    if args.output:
        args.output.write_text(json.dumps({"rows": rows, "colors": colors}, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
