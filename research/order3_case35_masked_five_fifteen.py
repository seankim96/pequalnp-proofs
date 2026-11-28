"""Verify 128-color feasibility for all physical fifth ORs after the specified masked pin."""
from collections import Counter
from base64 import b64decode
import csv
import gzip
import json

from order3_case35_free_partner_width import key
from order3_case35_pinned_operand_census import ALL, BASE, GRAPH, ROOT, SIZE, bounds, guard_unions, prefix_sources
from order3_case35_residual_receiver_colors import candidates, check, remove_resolved
from order3_case35_ten_eleven_mates import clique_ok


def run():
    prefix = [*prefix_sources(), BASE[4] | BASE[9]]
    pin = (BASE[5] & BASE[32]) | BASE[15]
    anchor = max((bounds(side)[0] for side in (pin >> 52, ALL ^ (pin >> 52))), key=int.bit_count)
    if anchor.bit_count()!=128 or not clique_ok(GRAPH,anchor):
        raise ValueError("missing common 128-clique")
    data = json.loads(gzip.decompress((ROOT / "case35-h19-7-9-critical-cliques-54.json.gz").read_bytes()))
    if check(GRAPH, anchor, [int(g, 16) for g in data["universal133"]]) != (128, 133):
        raise ValueError("global upper coloring changed")
    with gzip.open(ROOT / "case35-h19-4-9-free-mate-widths-55.csv.gz","rt") as source:
        widths = {int(r["truth_column"],16):int(r["minimum_free_bits"]) for r in csv.DictReader(source)}
    extra = json.loads(gzip.decompress((ROOT / "case35-h19-4-9-masked-five-fifteen-55.json.gz").read_bytes()))
    mates = guard_unions([*prefix,pin])
    independent = set(guard_unions(prefix))
    answers = {}
    for m in {key(w) for w in mates}:
        graph = remove_resolved(GRAPH,pin,m<<52)
        record = extra.pop(hex(m),None)
        if record is None:
            clique,colors = candidates(graph)
            lo,hi = check(graph,clique,colors)
        elif record[0]=="clique":
            clique = int(record[1],16)
            if not clique_ok(graph,clique):
                raise ValueError("invalid clique")
            lo,hi = clique.bit_count(),133
        elif record[0]=="color":
            labels = b64decode(record[1],validate=True)
            if len(labels)!=SIZE or max(labels)>=128:
                raise ValueError("invalid palette")
            colors = [0]*128
            for v,i in enumerate(labels):
                colors[i] |= 1<<v
            lo,hi = check(graph,anchor,[s for s in colors if s])
        else:
            raise ValueError("unknown witness")
        if hi<=128:
            answers[m] = 7
        elif lo>128:
            answers[m] = 8
        else:
            raise ValueError("unresolved threshold")
    if extra:
        raise ValueError("unused certificates")
    print("independent / actual bits",sorted(Counter((w in independent,answers[key(w)]) for w in mates).items()))
    print("free vs actual",sorted(Counter((widths[w],answers[key(w)]) for w in mates).items()))


if __name__=="__main__":
    run()
