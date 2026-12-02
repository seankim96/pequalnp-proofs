"""Discover or replay the 144-row certificate for the last two OR(15,44) products."""
import argparse
import gzip
import json
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix, vstack

from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_and_or_and import check_record
from order3_case35_h19_weighted_floor import fixed_port_certificate
from order3_case35_h19_zero_twelve_certificates import (
    BASE, POS, ROOT, envelope, independent, maximal, packing, prune_sources, witness_graph,
)
from order3_case35_signed_witness_table import supplies

PARENT = ROOT / "case35-h19-15-44-mask0-postmask-frontier-144.json.gz"
DIGEST = "d935100706bb25b8ecd97a609f0c630c0536ab858e8a8cfc1a1b4056e361d8f6"
LEDGER = ROOT / "case35-h19-15-44-mask0-saturated-145.jsonl.gz"


def discover(a, d):
    pool = prune_sources([*BASE, a, d])
    graph = witness_graph(pool)
    flags = [packing(tuple(sorted({col & POS for col in pool if not (col >> (52+j)) & 1
                                   and (col & POS).bit_count() > 1}))) for j in range(468)]
    u, v = np.where(np.triu(graph == 0, k=1))
    n = len(u)
    incompatible = coo_matrix((np.ones(2*n), (np.repeat(np.arange(n), 2),
                               np.column_stack((u, v)).ravel())), shape=(n, 468))
    matrix = vstack((incompatible, np.ones((1, 468))), format="csc")
    result = milp(-np.array(list(map(len, flags))), integrality=np.ones(468), bounds=Bounds(0, 1),
                  constraints=LinearConstraint(matrix, np.r_[np.full(n, -np.inf), 144],
                                                np.r_[np.ones(n), 144]),
                  options={"time_limit": 12, "threads": 1})
    print("HiGHS status", result.status)
    if result.x is None:
        raise ValueError("no candidate clique")
    rows = list(map(int, np.flatnonzero(result.x > 0.5)))
    off = independent(graph, [j for j in range(468) if not BASE[32] >> (52+j) & 1])
    evidence = fixed_port_certificate(pool, graph)
    if evidence is None:
        raise ValueError("no four-port certificate")
    edges, (fibers, _, limit) = evidence
    assert limit == 4
    cert = dict(packs=[[j, flags[j]] for j in rows], guard=off, incompatible=edges)
    extra = dict(kind="saturated-matching-144", fibers=fibers)
    return [hex(a), hex(d), cert, extra, check_record((a, d, cert, extra))[2]]


def main(output):
    left, dep = frontier(PARENT, DIGEST)
    rep, = maximal(left | dep)
    anchor = BASE[3] & BASE[15]
    a, d = envelope(anchor), envelope(rep)
    if output:
        row = discover(a, d)
    else:
        with gzip.open(LEDGER, "rt") as f:
            row, = map(json.loads, f)
    x, y, cert, extra, recorded = row
    if (int(x, 16), int(y, 16)) != (a, d):
        raise ValueError("unexpected donors")
    _, _, floor, k, width, charge, _ = check_record((a, d, cert, extra), with_profile=True)
    if floor != recorded or not all(supplies(a, t, BASE[32]) or supplies(d, t, BASE[32])
                                     for t in {anchor} | left | dep):
        raise ValueError("incomplete signed cover")
    # Check the canonical matching models by polynomial convolution as well.
    # A charged parent contributes (1+2x), an exempt parent contributes 3.
    # A free bit contributes (1+x) or 2, respectively.
    for edges, expected in enumerate((312, 294, 336)):
        outcomes = []
        for exempt_parents in range(min(2, edges)+1):
            if edges == 2 and exempt_parents:
                continue
            free = 8-2*edges
            exempt_free = 2-exempt_parents
            hist = [3**exempt_parents * 2**exempt_free]
            for mult in [2]*(edges-exempt_parents) + [1]*(free-exempt_free):
                hist = [a+b for a,b in zip([*hist, 0], [0, *(mult*h for h in hist)])]
            weights = [i for i, count in enumerate(hist) for _ in range(count)]
            outcomes.append(sum(weights[:k]))
        assert min(outcomes) == expected
    print("independent / dependent / maximal", len(left), len(dep), len(maximal(left | dep)))
    print("rows / width / complementary charge / OR floor", k, width, charge, floor)
    print("edges / higher fibers", len(cert["incompatible"]), len(extra["fibers"]))
    if output:
        output.write_bytes(gzip.compress((json.dumps(row, separators=(",", ":"))+"\n").encode(), mtime=0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--discover", type=Path, help="write a newly checked ledger to this path")
    main(parser.parse_args().discover)
