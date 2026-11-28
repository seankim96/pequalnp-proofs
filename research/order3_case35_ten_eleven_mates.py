"""Classify every fifth-OR column at the 69-color threshold for OR(10,11)."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from itertools import combinations_with_replacement
import json

from order3_case35_pinned_operand_census import (
    ALL, BASE, EXCEPTIONS, GRAPH, OPERANDS, PREFIX, ROOT, SIZE, bounds, csv_bytes, guard_unions, members,
)
from order3_case35_h19_masked_point_pairs import dominates
from order3_case35_residual_receiver_colors import candidates, check, remove_resolved
from order3_case35_receiver_fractional_colors import verify as check_delta


PIN = PREFIX[10] | PREFIX[11]
BEFORE = set(OPERANDS)
ALL_MATES = guard_unions([*PREFIX, PIN])
WITNESSES = ROOT / "case35-h19-9-11-all-mates-53.json.gz"


def clique_ok(graph, cl):
    return cl > 0 and not cl & ~ALL and all(not ((cl ^ (1 << v)) & ~graph[v]) for v in members(cl))


def fiber_lower(side):
    clique, _ = bounds(side)
    if not clique_ok(GRAPH, clique) or clique & ~side:
        if side or clique:
            raise ValueError("invalid fiber lower certificate")
    return clique


def certify(job):
    mate, record, shared, strengthened = job
    g = remove_resolved(GRAPH, PIN, mate)
    if record is None:
        m = mate >> 52
        large = max([fiber_lower(m), fiber_lower(ALL ^ m), *strengthened], key=int.bit_count)
        if large.bit_count() <= 69 or not clique_ok(g, large):
            raise ValueError("missing witness for a mate")
        return False, large.bit_count(), "mate fiber"
    tag, data = record
    if tag == "clique":
        cl = int(data, 16)
        if cl.bit_count() <= 69 or not clique_ok(g, cl):
            raise ValueError("invalid above-threshold witness")
        return False, cl.bit_count(), tag
    if tag == "color":
        cl, hi = check(g, shared, [int(s, 16) for s in data])
        if cl != 69 or hi != 69:
            raise ValueError("invalid exact-69 witness")
        return True, hi, tag
    raise ValueError("unknown witness type")


def main(action):
    extra = {int(key,16): record for key,record in json.loads(gzip.decompress(WITNESSES.read_bytes())).items()}
    if set(extra) - set(ALL_MATES):
        raise ValueError("certificate outside the fifth-OR domain")
    stronger = {}
    for key, masks in json.loads(EXCEPTIONS.read_text()).items():
        i, j = map(int,key.split(","))
        stronger[PREFIX[i] | PREFIX[j]] = [int(s,16) for s in masks]
    shared = max(stronger[PIN], key=int.bit_count)
    if not (shared.bit_count() == 69 and clique_ok(GRAPH, shared) and not shared & ~(PIN >> 52)):
        raise ValueError("the partner-independent lower bound changed")
    representations = {}
    available = [*PREFIX, PIN]
    sources = [(i, guard, w & BASE[32] if guard else w)
               for i, w in enumerate(available) for guard in (0,1)]
    for (i, mi, u), (j, mj, v) in combinations_with_replacement(sources, 2):
        representations.setdefault(u|v,(i,mi,j,mj))
    if set(representations) != set(ALL_MATES):
        raise ValueError("physical OR enumeration differs")
    rows = [("index", "left", "left_masked", "right", "right_masked", "new_column",
             "attains_69", "certified_lower", "method", "escapes_operand_dominance", "escapes_all_old_donors")]
    counts = Counter()
    with ProcessPoolExecutor(max_workers=4) as pool:
        jobs = ((w, extra.get(w), shared, stronger.get(w, [])) for w in ALL_MATES)
        for idx, (w, (exact, lo, method)) in enumerate(zip(ALL_MATES, pool.map(certify, jobs, chunksize=8))):
            product = w & PIN
            trivial = any(dominates(v, product) for v in (PIN, w, PIN & BASE[32], w & BASE[32]))
            supplied = trivial or any(dominates(v, product) or dominates(v & BASE[32], product) for v in available)
            new = w not in BEFORE
            counts[new,exact] += 1
            rows.append((idx,*representations[w], int(new),int(exact),lo,method,int(not trivial),int(not supplied)))
    print("new column, exact 69", sorted(counts.items()))
    wins = [r for r in rows[1:] if r[6]]
    print("threshold witnesses",len(wins),"escape operand dominance",sum(r[-2] for r in wins),
          "escape all old donors",sum(r[-1] for r in wins))
    data = csv_bytes(rows)
    out = ROOT / "case35-h19-9-11-all-mates-53.csv.gz"
    if action == "write":
        out.write_bytes(gzip.compress(data,mtime=0))
    elif gzip.decompress(out.read_bytes()) != data:
        raise ValueError("the stored fifth-OR classification changed")


def certify_width(job):
    mask, shared, delta = job
    graph = remove_resolved(GRAPH, PIN, mask << 52)
    clique, colors = candidates(graph)
    lo, hi = check_delta(graph, [hex(clique), list(map(hex, colors))], delta)
    if not clique_ok(graph, shared):
        raise ValueError("the common 69-clique was lost")
    lo = max(lo, shared.bit_count())
    if lo <= 128 < hi:
        for side in (mask, ALL ^ mask):
            cl = fiber_lower(side)
            if cl and not clique_ok(graph, cl):
                raise ValueError("a fiber clique was lost at the second receiver")
            lo = max(lo, cl.bit_count())
    if (lo-1).bit_length() != (hi-1).bit_length():
        raise ValueError("unresolved free-bit width")
    return mask, (lo, hi)


def widths(action):
    data = (ROOT / "case35-h19-9-11-mate-width-refinements-53.json.gz").read_bytes()
    delta = {int(k, 16): v for k, v in json.loads(gzip.decompress(data)).items()}
    shared = max((int(x, 16) for x in json.loads(EXCEPTIONS.read_text())["10,11"]), key=int.bit_count)
    masks = [min(w >> 52, ALL ^ (w >> 52)) for w in ALL_MATES]
    if set(delta) - set(masks):
        raise ValueError("unused refinement")
    with ProcessPoolExecutor(max_workers=3) as pool:
        tasks = ((m, shared, delta.get(m, {})) for m in sorted(set(masks)))
        results = dict(pool.map(certify_width, tasks, chunksize=6))
    rows = [("mate_index", "lower", "upper", "minimum_free_bits")]
    counts = Counter()
    for i, m in enumerate(masks):
        lo, hi = results[m]
        k = (lo-1).bit_length()
        counts[k] += 1
        rows.append((i,lo,hi,k))
    print("all fifth-OR columns, minimum free bits", sorted(counts.items()))
    data = csv_bytes(rows)
    out = ROOT / "case35-h19-9-11-all-mate-widths-53.csv.gz"
    if action == "write":
        out.write_bytes(gzip.compress(data, mtime=0))
    elif gzip.decompress(out.read_bytes()) != data:
        raise ValueError("the recorded free-bit census changed")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("write","verify"))
    p.add_argument("--free-bits", action="store_true", help="Replay the separate 128-color threshold census")
    args = p.parse_args()
    if args.free_bits:
        widths(args.action)
    else:
        main(args.action)
