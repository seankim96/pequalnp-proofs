"""Rebuild the second-OR envelope under one specified first grant."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_rank3_third_or import digest, unions
from order3_case35_rank53_third_cover import screen_choices


def census(first_rank):
    b = tuple(parent_pool())
    def choices(bank):
        return unions(set(bank) | {w & b[32] for w in bank})
    firsts = choices(b)
    first = firsts[first_rank]
    bank = (*b,first)
    seconds = choices(bank)
    excluded, remaining = screen_choices(bank,canonical_terms(bank)[1],seconds,19)
    return dict(assignment='L-meta-2625',first_rank=first_rank,first_word=hex(first),
                first_choices_sha256=digest(firsts),second_choices=len(seconds),
                second_choices_sha256=digest(seconds),remaining_indices=remaining,
                excluded_sha256=sha256(json.dumps(excluded,separators=(',',':')).encode()).hexdigest())


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('first_rank',type=int)
    args=ap.parse_args()
    print(json.dumps(census(args.first_rank),separators=(',',':')))
