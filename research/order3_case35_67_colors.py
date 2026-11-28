"""Verify the 67-color threshold for all 78 raw point-pair third ORs."""
from collections import Counter
import csv
from functools import cache
import gzip
import io
from itertools import combinations, combinations_with_replacement
import json

from order3_case35_pinned_operand_census import check_fiber
from order3_case35_h19_masked_point_pairs import dominates, guard_unions, prefix_sources
from order3_case35_residual_receiver_colors import (
    ALL, BASE, ROOT, check, remove_resolved, starting_graph,
)


def verify():
    graph = starting_graph(True)
    prefix = [*prefix_sources(), BASE[1] | BASE[4]]
    pin = prefix[12] | prefix[22]
    independent = set(guard_unions(prefix))
    mates = guard_unions([*prefix, pin])
    catalog = json.loads(gzip.decompress((ROOT / "case35-h19-7-9-critical-cliques-54.json.gz").read_bytes()))
    palette = [int(c, 16) for c in catalog["universal133"]]
    cliques = [int(c, 16) for c in catalog["cliques133"]]
    for clique in cliques:
        if check(graph, clique, palette) != (133, 133):
            raise ValueError("wrong baseline certificate")
    prefix_name = "case35-h19-1-4-pin-12-22-"
    header, rows = json.loads(gzip.decompress((ROOT / (prefix_name + "palette-deficiency-56.json.gz")).read_bytes()))
    exceptions = json.loads(gzip.decompress((ROOT / (prefix_name + "exceptions-56.json.gz")).read_bytes()))
    if [int(row[0], 16) for row in rows] != mates:
        raise ValueError("incomplete mate enumeration")
    left, right = ([int(x, 16) for x in header[key]] for key in ("left", "right"))
    pin_bits = pin >> 52
    anchor = max((clique & part for clique in cliques for part in (pin_bits, ALL ^ pin_bits)),
                 key=int.bit_count)
    if anchor.bit_count() != 67:
        raise ValueError("wrong universal lower bound")
    counts = Counter()
    useful = 0
    for encoded, matching, _ in rows:
        mate = int(encoded, 16)
        mask = mate >> 52
        # Each mate fiber retains all base edges. Restricting a checked clique
        # to this fiber gives a lower bound regardless of the coloring chosen.
        if any(max((c & mask).bit_count(), (c & ~mask).bit_count()) >= 68 for c in cliques):
            verdict = "over"
        else:
            residual = remove_resolved(graph, pin, mate)
            if -1 not in matching:
                if sorted(matching) != list(range(67)) or len(left) != 67 or len(right) != 67:
                    raise ValueError("invalid palette permutation")
                colors = [l | right[j] for l, j in zip(left, matching)]
                lower, upper = check(residual, anchor, colors)
            else:
                tag, cert = exceptions.pop(encoded)
                if tag == "clique":
                    lower, upper = check(residual, int(cert, 16), palette)
                elif tag == "palette":
                    lower, upper = check(residual, anchor, [int(x, 16) for x in cert])
                else:
                    raise ValueError("unknown certificate")
            if lower == upper == 67:
                verdict = "exact"
                useful += not any(dominates(v, pin & mate) for v in (pin, mate, pin & BASE[32], mate & BASE[32]))
            elif lower > 67:
                verdict = "over"
            else:
                raise ValueError("unsettled threshold")
        counts[mate in independent, verdict] += 1
    if exceptions or sum(counts.values()) != len(mates):
        raise ValueError("threshold census mismatch")
    verify_layouts(graph, cliques, palette)
    return counts, useful


def verify_layouts(graph, cliques, palette):
    """Use single-operand fiber obstructions before testing complete pairs."""
    data = ROOT / "case35-h19-all-raw-67-colors-56.json.gz"
    fibers, pairs = json.loads(gzip.decompress(data.read_bytes()))
    fiber_certs = {int(mask, 16): (tag, cert) for mask, tag, cert in fibers}
    if len(fiber_certs) != len(fibers):
        raise ValueError("duplicate fiber certificate")
    guard = BASE[32]

    def split(w):
        mask = w >> 52
        return min(mask, ALL ^ mask)

    @cache
    def fiber_lower(mask):
        return max((c & s for c in cliques for s in (mask, ALL ^ mask)), key=int.bit_count)

    # A fixed operand cannot separate any edge within either of its fibers.
    # Conversely, a second copy of that operand permits the same 67 labels to
    # be reused on opposite sides, whenever both fibers admit them.
    eligible = set()
    for mask, (tag, cert) in fiber_certs.items():
        if tag == "palette":
            for side, groups in zip((mask, ALL ^ mask), cert, strict=True):
                groups = [int(c, 16) for c in groups]
                check_fiber(side, side & -side, groups)
                if len(groups) > 67:
                    raise ValueError("excess fiber colors")
            eligible.add(mask)
        elif tag == "clique":
            c = int(cert, 16)
            if (c & mask and c & ~mask) or check(graph, c, palette)[0] <= 67:
                raise ValueError("invalid single-operand exclusion")
        else:
            raise ValueError("unknown fiber certificate")

    @cache
    def allowed(mask):
        if fiber_lower(mask).bit_count() > 67:
            return False
        if mask not in fiber_certs:
            raise ValueError("missing single-operand certificate")
        return mask in eligible

    checked = {}
    for a, b, tag, cert in pairs:
        x, y = int(a, 16), int(b, 16)
        residual = remove_resolved(graph, x << 52, y << 52)
        if tag == "palette":
            lower, upper = check(residual, fiber_lower(x), [int(c, 16) for c in cert])
            if lower != 67 or upper != 67:
                raise ValueError("67-color certificate mismatch")
            fits = True
        elif tag == "clique":
            if check(residual, int(cert, 16), palette)[0] <= 67:
                raise ValueError("clique too small to exclude 67")
            fits = False
        else:
            raise ValueError("unknown two-operand certificate")
        if (x, y) in checked:
            raise ValueError("duplicate projection")
        checked[x, y] = fits

    seen = set()
    def feasible(x, y):
        a, b = sorted((split(x), split(y)))
        if not allowed(a) or not allowed(b):
            return False
        seen.add((a, b))
        return checked[a, b]

    columns = ("third_a", "third_b", "fourths", "eligible_fourths", "independent",
               "independent_exact67", "independent_exact67_undominated", "dependent",
               "dependent_exact67", "dependent_exact67_undominated")
    table = []
    for i, j in combinations(range(13), 2):
        prefix = [*prefix_sources(), BASE[i] | BASE[j]]
        ordinary = set(prefix) | {w & guard for w in prefix}
        fourths = guard_unions(prefix)
        admissible = [x for x in fourths if allowed(split(x))]
        fits = Counter()

        def count(kind, x, y):
            if feasible(x, y):
                fits[kind] += 1
                if not any(dominates(v, x & y) for v in (x, y, x & guard, y & guard)):
                    fits[kind + "_undominated"] += 1

        for x, y in combinations_with_replacement(admissible, 2):
            count("independent", x, y)
        total_dep = 0
        for x in fourths:
            xg = x & guard
            dependent = {a | b for a in (x, xg) for b in ordinary | {x, xg}}
            total_dep += len(dependent)
            if split(x) in eligible:
                for y in dependent:
                    count("dependent", x, y)
        n = len(fourths)
        table.append((i, j, n, len(admissible), n*(n+1)//2, fits["independent"],
                      fits["independent_undominated"], total_dep, fits["dependent"], fits["dependent_undominated"]))
    if seen != set(checked):
        raise ValueError("unused pair witnesses")
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerows([columns, *table])
    target = ROOT / "case35-h19-all-raw-67-colors-56.csv"
    if target.read_text() != out.getvalue():
        raise ValueError("per-case census changed")
    print("Totals across 78 raw pairs:", dict(zip(columns[2:], map(sum, zip(*(r[2:] for r in table))))))


if __name__ == "__main__":
    counts, useful = verify()
    print("Independent and additional dependent fifth ORs, 67-color threshold:", counts)
    print("67-color mates whose AND escapes operand/guard-mask dominance:", useful)
