"""Reconstruct exactly which second-grant roots the recorded searches close."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from functools import reduce
from operator import and_
from order3_case35_rank3_third_or import digest, unions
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
    processed = {parent.name}
    completed_jobs = {}
    for path in passes:
        stage = json.loads(path.read_bytes())
        if 'conditional' in stage and 'representatives' in stage:
            from order3_case35_third_representatives import audit
            assert stage['frontier'] == parent.name
            dependencies = audit(path)
            pending = {node[:2] for node in frontier}
            solved = {node for node,donor in dependencies.items() if donor not in pending}
            frontier = {node for node in frontier if node[:2] not in solved}
            processed.add(path.name)
            continue
        if 'witnesses' in stage and ('closed_seconds' in stage or stage.get('closed_third_menu')):
            if stage.get('closed_third_menu'):
                from order3_case35_closed_third_menu import audit
            else:
                from order3_case35_repair_audit import audit
            assert stage['frontier'] == parent.name
            if 'stage' in stage:
                assert stage['stage'] in processed
                assert hashes[stage['stage']] == stage['stage_sha256']
            proved = audit(path)
            frontier = {node for node in frontier if node[:2] not in proved}
            processed.add(path.name)
            continue
        processed.add(path.name)
        assert hashes[stage['parent']] == stage['parent_sha256']
        assert stage.get('first_rank') == data.get('first_rank')
        if 'representatives' in stage:
            selection = path.with_name(stage['representatives']).read_bytes()
            assert sha256(selection).hexdigest() == stage['representatives_sha256']
            chosen = json.loads(selection)
            assert chosen['frontier_sha256'] == stage['parent_sha256']
            assert set(tuple(j['path']) for j in stage['jobs']) <= set(map(tuple,chosen['representatives']))
        for job in stage['jobs']:
            node = tuple(job['path'])
            if node in completed_jobs:
                # Overlapping passes may replay a node. Require identical results.
                assert job == completed_jobs[node]
                continue
            assert node in frontier
            if job['verdict'] == 'UNKNOWN':
                continue
            assert job['verdict'] == 'COMPLETE'
            survivors = job['survivors']
            assert survivors == sorted(set(survivors)) and all(0 <= r < job['count'] for r in survivors)
            completed_jobs[node] = job
            frontier.remove(node)
            frontier.update((*node,r) for r in survivors)
    roots = {p[0] for p in frontier}
    # A conjunction of a closed bank may dominate an open second grant.
    # Negative rows must decrease, positive rows must increase.
    bank = tuple(parent_pool())
    first_rank = data.get('first_rank')
    if first_rank is None:
        first = bank[28] | bank[34]
        first_metadata = dict(first=[28,34])
    else:
        firsts = unions(set(bank) | {w & bank[32] for w in bank})
        assert digest(firsts) == data['first_choices_sha256']
        first = firsts[first_rank]
        assert first == int(data['first_word'],16)
        first_metadata = {k:data[k] for k in ('first_rank','first_word','first_choices_sha256','second_choices_sha256')}
    base = (*bank, first)
    seconds = unions(set(base) | {w & bank[32] for w in base})
    assert len(seconds) == data.get("second_choices", 2515)
    if first_rank is not None:
        assert digest(seconds) == data["second_choices_sha256"]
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
    return dict(second_choices=len(seconds),transfers=transfers,assignment='L-meta-2625',**first_metadata,input_sha256=hashes,
                excluded=[r for r, in original if r not in roots],
                remaining_indices=sorted(roots),next_paths=sorted(frontier))

if __name__ == '__main__':
    print(json.dumps(assemble(Path(sys.argv[1]),list(map(Path,sys.argv[2:]))),separators=(',', ':')))
