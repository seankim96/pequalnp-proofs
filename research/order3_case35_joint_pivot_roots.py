"""Replay the simultaneous-pivot bound on every unresolved first-OR grant."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant_search import extend_terms
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_joint_pivots import canonical_cover, direct_cover


def audit(prior):
    raw = gzip.decompress(Path(prior["parent_archive"]).read_bytes())
    assert sha256(raw).hexdigest() == prior["parent_inflated_sha256"]
    grants = json.loads(raw)
    base = tuple(parent_pool())
    _, terms = canonical_terms(base)
    solvers = [cover_solver(base, r) for r in range(468)]
    sizes = [solve(FLAGS) for solve in solvers]
    assert max(sizes) == 19
    hard = [r for r, size in enumerate(sizes) if size == 19]
    for index in prior["remaining_indices"]:
        grant = int(grants[index], 16)
        bank = (*base, grant)
        pivots = [r for r in hard if cover_solver(bank, r)(FLAGS) == 19]
        # A cover can either ignore the new wire or use it once.
        assert pivots == [r for r in hard if grant >> (52 + r) & 1
                          or solvers[r](FLAGS & ~grant) >= 18]
        bound = None
        if pivots:
            forbidden = sum(1 << (52 + r) for r in pivots)
            operands = [v for v in extend_terms(terms, grant) if not v & forbidden]
            bound = canonical_cover(operands)(FLAGS)
            assert bound == direct_cover(bank, pivots)(FLAGS)
        yield [index, pivots, bound]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("prior", type=Path)
    args = ap.parse_args()
    for record in audit(json.loads(gzip.decompress(args.prior.read_bytes()))):
        print(json.dumps(record), flush=True)
