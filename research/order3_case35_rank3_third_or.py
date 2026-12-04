"""Replay one-OR savings at the third OR after second-column rank 3."""
from hashlib import sha256
from itertools import combinations_with_replacement
from functools import reduce
from operator import and_
from pathlib import Path
import gzip
import json

from order3_case35_first_or_envelopes import canonical_terms, dominates
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS

PARENT = Path("research/results/case35-twenty-or-28-34-196.json.gz")
ALL = (1 << 520) - 1


def unions(columns):
    return sorted({a | b for a, b in combinations_with_replacement(columns, 2)})


def digest(words):
    return sha256(b"".join(w.to_bytes(65, "little") for w in words)).hexdigest()


def census():
    parent = json.loads(gzip.decompress(PARENT.read_bytes()))
    bank = tuple(parent_pool())
    first = bank[28] | bank[34]
    base = (*bank, first)
    masked = set(base) | {w & bank[32] for w in base}
    seconds = unions(masked)
    assert digest(seconds) == parent["ordered_seconds_sha256"]
    rank = parent["remaining_indices"][0]
    assert rank == 3
    second = seconds[rank]
    _, terms = canonical_terms(base)
    donors = unions(terms)
    _, operands = canonical_terms((*base, second))
    thirds = unions(operands)

    def factors(target):
        return [w for w in base if not (target & FLAGS & ~w)]

    def can(target, donor, meet, nonempty):
        return ((nonempty and dominates(meet, target)) or
                (not (target & FLAGS & ~donor) and dominates(meet & donor, target)))

    factors2 = factors(second)
    meet2 = reduce(and_, factors2, ALL)
    eligible = [d for d in donors if can(second, d, meet2, bool(factors2))]
    assert eligible
    witnesses = []
    unresolved = []
    for i, target in enumerate(thirds):
        fs = factors(target)
        meet = reduce(and_, fs, ALL)
        donor = next((d for d in eligible if can(target, d, meet, bool(fs))), None)
        if donor is None:
            unresolved.append(i)
            continue
        witnesses.append((i, donor))
    # Independent exhaustive row replay, including the nonempty-AND convention.
    def replay(target, donor):
        cols = [w for w in (*base, donor)
                if all(not ((target >> r) & 1) or ((w >> r) & 1) for r in range(52))]
        assert cols
        for r in range(520):
            value = all((w >> r) & 1 for w in cols)
            assert value >= ((target >> r) & 1) if r < 52 else value <= ((target >> r) & 1)

    for d in {d for _, d in witnesses}:
        replay(second, d)
    for i, donor in witnesses:
        replay(thirds[i], donor)
    return dict(second_rank=rank, second_hex=hex(second), first_operands=[28, 34],
                parent_sha256=sha256(PARENT.read_bytes()).hexdigest(),
                third_terms=len(operands), third_count=len(thirds), third_sha256=digest(thirds),
                donors=len(donors), eligible=len(eligible), excluded=len(witnesses),
                next_ranks=unresolved, witnesses=[[i, hex(d)] for i,d in witnesses])


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    result = census()
    if args.write:
        args.write.write_bytes(gzip.compress(json.dumps(result, separators=(",", ":")).encode(), mtime=0))
    if args.verify:
        assert result == json.loads(gzip.decompress(args.verify.read_bytes()))
    print({k:v for k,v in result.items() if k not in ("next_ranks", "witnesses")})
    print("remaining", len(result["next_ranks"]), "first", result["next_ranks"][:1])
