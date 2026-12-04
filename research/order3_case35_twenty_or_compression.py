"""Spend one suffix OR to dominate both initial ORs of the 20-OR split."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
from functools import reduce
from itertools import combinations_with_replacement
from operator import and_

from order3_case35_first_or_envelopes import canonical_terms, dominates
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS


def substitute(bank, target, grant):
    factors = [w for w in (*bank, grant) if not (target & FLAGS & ~w)]
    if not factors:
        return False
    return dominates(reduce(and_, factors), target)


def census():
    bank = tuple(parent_pool())
    first = bank[28] | bank[34]
    _, terms = canonical_terms(bank)
    # Each canonical term is a realizable nonempty conjunction of original inputs.
    donors = sorted({a | b for a, b in combinations_with_replacement(terms, 2)})
    eligible = [g for g in donors if substitute(bank, first, g)]
    wires = set((*bank, first))
    wires.update([w & bank[32] for w in wires])
    seconds = sorted({a | b for a, b in combinations_with_replacement(wires, 2)})
    covered = []
    for idx, target in enumerate(seconds):
        base = [w for w in bank if not (target & FLAGS & ~w)]
        # All admissible base factors give the strongest conjunction on negatives.
        meet = reduce(and_, base, (1 << 520) - 1)
        for g in eligible:
            if base and dominates(meet, target):
                replacement = meet
            elif not (target & FLAGS & ~g) and dominates(meet & g, target):
                replacement = meet & g
            else:
                continue
            assert dominates(replacement, target) and substitute(bank, target, g)
            covered.append((idx, g))
            break
    # Replay the proposed donor substitutions one test row at a time.
    for idx, g in covered:
        for target in (first, seconds[idx]):
            factors = [w for w in (*bank, g) if not (target & FLAGS & ~w)]
            assert factors
            for row in range(520):
                actual = all(w >> row & 1 for w in factors)
                wanted = bool(target >> row & 1)
                assert actual >= wanted if row < 52 else actual <= wanted
    # Directly check which second values cannot be supplied using the first grant itself.
    first_only_ids = {i for i, y in enumerate(seconds) if substitute(bank, y, first)}
    covered_ids = {i for i, _ in covered}
    assert first_only_ids <= covered_ids
    first_only = len(first_only_ids)
    return dict(wires=len(wires), seconds=len(seconds), donors=len(donors),
                first_eligible=len(eligible), first_only=first_only, covered=len(covered),
                additional=len(covered) - first_only, unclassified=len(seconds) - len(covered),
                first_operands=[28, 34], guard_wire=32,
                ordered_seconds_sha256=sha256(b"".join(w.to_bytes(65, "little") for w in seconds)).hexdigest(),
                witnesses=[[idx, hex(g)] for idx, g in covered],
                remaining_indices=sorted(set(range(len(seconds))) - covered_ids))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    record = census()
    if args.verify:
        assert record == json.loads(gzip.decompress(args.verify.read_bytes()))
    print({k: v for k, v in record.items() if k not in ("witnesses", "remaining_indices")})
