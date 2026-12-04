"""Reconstruct exactly which second-grant roots the recorded searches close."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from functools import reduce
from operator import and_
from order3_case35_rank3_third_or import unions
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS

def assemble(parent, passes):
    data = json.loads(parent.read_bytes())
    original = [(r,) for r in data['remaining_indices']]
    frontier = set(map(tuple, data.get("next_paths", original)))
    assert {p[0] for p in frontier} == set(data["remaining_indices"])
    hashes = {}
    for path in [parent,*passes]:
        hashes[path.name] = sha256(path.read_bytes()).hexdigest()
    for path in passes:
        stage = json.loads(path.read_bytes())
        assert hashes[stage['parent']] == stage['parent_sha256']
        for job in stage['jobs']:
            node = tuple(job['path'])
            assert node in frontier
            if job['verdict'] == 'UNKNOWN':
                continue
            assert job['verdict'] == 'COMPLETE'
            survivors = job['survivors']
            assert survivors == sorted(set(survivors)) and all(0 <= r < job['count'] for r in survivors)
            frontier.remove(node)
            frontier.update((*node,r) for r in survivors)
    roots = {p[0] for p in frontier}
    # A conjunction of a closed bank may dominate an open second grant.
    # Negative rows must decrease, positive rows must increase.
    bank = tuple(parent_pool())
    base = (*bank, bank[28] | bank[34])
    seconds = unions(set(base) | {w & bank[32] for w in base})
    assert len(seconds) == data.get("second_choices", 2515) == 2515
    closed = sorted(set(range(len(seconds))) - roots)
    transfers = []
    for rank in sorted(roots):
        target = seconds[rank]
        indices = [i for i,w in enumerate(base) if not (target & FLAGS & ~w)]
        meet = reduce(and_, (base[i] for i in indices), (1<<520)-1)
        for donor in closed:
            w = seconds[donor]
            if (target & FLAGS & ~w) or (meet & w & ~FLAGS & ~target):
                continue
            fs = (*[base[i] for i in indices], w)
            for row in range(520):
                supplied = all((v>>row)&1 for v in fs)
                required = (target>>row)&1
                assert supplied >= required if row<52 else supplied <= required
            transfers.append(dict(rank=rank,donor=donor,base_factors=indices))
            break
    transferred={r["rank"] for r in transfers}
    frontier={node for node in frontier if node[0] not in transferred}
    roots-=transferred
    return dict(second_choices=len(seconds),transfers=transfers,assignment='L-meta-2625',first=[28,34],input_sha256=hashes,
                excluded=[r for r, in original if r not in roots],
                remaining_indices=sorted(roots),next_paths=sorted(frontier))

if __name__ == '__main__':
    print(json.dumps(assemble(Path(sys.argv[1]),list(map(Path,sys.argv[2:]))),separators=(',', ':')))
