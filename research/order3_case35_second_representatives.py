"""Find sufficient second ranks for the relaxed suffix at a fixed first rank."""
import argparse
from functools import reduce
from hashlib import sha256
import json
from operator import and_
from pathlib import Path

from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS
from order3_case35_rank3_third_or import digest, unions
from order3_case35_shared_menu_replay import direct_test


def representatives(frontier):
    f = json.loads(frontier.read_bytes())
    bank = tuple(parent_pool())
    def choices(b):
        return unions(set(b) | {v & bank[32] for v in b})

    firsts = choices(bank)
    assert digest(firsts) == f['first_choices_sha256']
    base = (*bank, firsts[f['first_rank']])
    seconds = choices(base)
    assert digest(seconds) == f['second_choices_sha256']
    ranks = f['remaining_indices']
    donors = {}
    for target in ranks:
        accepts = direct_test(base, seconds[target])
        donors[target] = {r for r in ranks if accepts(seconds[r])}
        assert target in donors[target]
    # An equivalent donor of smaller rank breaks ties. A strict donor dominates.
    reps = [r for r in ranks if all(r in donors[d] and r <= d for d in donors[r])]
    transfers = []
    for target in ranks:
        if target in reps:
            continue
        donor = next(d for d in reps if d in donors[target])
        augmented = (*base, seconds[donor])
        word = seconds[target]
        fs = [i for i, v in enumerate(augmented) if not word & FLAGS & ~v]
        meet = reduce(and_, (augmented[i] for i in fs))
        for row in range(520):
            supplied, wanted = (meet >> row) & 1, (word >> row) & 1
            assert supplied >= wanted if row < 52 else supplied <= wanted
        transfers.append(dict(target=target, donor=donor, factors=fs))
    return dict(parent=frontier.name,parent_sha256=sha256(frontier.read_bytes()).hexdigest(),
                first_rank=f['first_rank'], representatives=reps, conditional_transfers=transfers)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frontier',type=Path)
    print(json.dumps(representatives(parser.parse_args().frontier),separators=(',',':')))
