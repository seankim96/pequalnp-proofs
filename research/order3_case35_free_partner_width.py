"""Classify the best bit width of one fixed Boolean operand and a freely chosen partner."""
import argparse
from collections import Counter
import gzip
import json

from order3_case35_pinned_operand_census import (
    ALL, BASE, GRAPH, ROOT, bounds, check_fiber, csv_bytes, guard_unions, prefix_sources,
)
from order3_case35_residual_receiver_colors import check
from order3_case35_ten_eleven_mates import clique_ok


def columns():
    prefix = [*prefix_sources(), BASE[4] | BASE[9]]
    fourth = guard_unions(prefix)
    old = set(prefix) | {w & BASE[32] for w in prefix}
    dependent = []
    for pin in fourth:
        sources = {pin, pin & BASE[32]}
        dependent.append({a | b for a in sources for b in old | sources})
    return fourth, dependent, sorted(set(fourth).union(*dependent))


def key(word):
    mask = word >> 52
    return min(mask, ALL ^ mask)


def run(mode):
    fourth, dependent, all_words = columns()
    data = json.loads(gzip.decompress((ROOT / "case35-h19-7-9-critical-cliques-54.json.gz").read_bytes()))
    palette = [int(x,16) for x in data["universal133"]]
    cliques = [int(x,16) for x in data["cliques133"]]
    if check(GRAPH,cliques[0],palette) != (133,133):
        raise ValueError("invalid global bounds")
    if not all(c.bit_count()==133 and clique_ok(GRAPH,c) for c in cliques):
        raise ValueError("invalid clique catalog")
    extra = {int(k,16):int(v,16) for k,v in json.loads((ROOT / "case35-h19-4-9-free-mate-cliques-55.json").read_text()).items()}
    used = set()

    def classify(mask):
        for side in (mask,ALL ^ mask):
            if any((c & side).bit_count()>128 for c in cliques):
                return 8
        for side in (mask,ALL ^ mask):
            if sum(bool(g & side) for g in palette)<=128:
                continue
            clique, colors = bounds(side)
            check_fiber(side,clique,colors)
            if side in extra:
                clique = extra[side]
                used.add(side)
                if clique & ~side or not clique_ok(GRAPH,clique):
                    raise ValueError("additional clique fails")
            if clique.bit_count()>128:
                return 8
            if len(colors)>128:
                raise ValueError("threshold undecided")
        return 7

    widths = {m:classify(m) for m in sorted({key(w) for w in all_words})}
    if used != set(extra):
        raise ValueError("unexpected strengthening")
    bits = {w:widths[key(w)] for w in all_words}
    high = sum(bits[x]==8 for x in fourth)
    n = len(fourth)
    count_dep = sum(sum(bits[x]==8 or bits[y]==8 for y in dep) for x,dep in zip(fourth,dependent))
    count_ind = n*(n+1)//2 - (n-high)*(n-high+1)//2
    rows = csv_bytes([("truth_column","minimum_free_bits"),*((hex(w),bits[w]) for w in all_words)])
    target = ROOT / "case35-h19-4-9-free-mate-widths-55.csv.gz"
    if mode=="write":
        target.write_bytes(gzip.compress(rows,mtime=0))
    elif gzip.decompress(target.read_bytes())!=rows:
        raise ValueError("column classification changed")
    print("distinct splits",len(widths),"all columns",dict(Counter(bits.values())),
          "fourth columns",dict(Counter(bits[w] for w in fourth)))
    print("forced eight bits for actual OR pairs: independent",count_ind,"of",n*(n+1)//2,
          "dependent",count_dep,"of",sum(map(len,dependent)))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=["write","verify"])
    run(parser.parse_args().mode)
