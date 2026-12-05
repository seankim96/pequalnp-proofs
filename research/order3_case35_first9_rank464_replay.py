"""Replay (9,464,2514), then test a two-pivot packing at each surviving child's fifth OR."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from order3_case35_first5_rank61_replay import FLAGS, children, digest, survivors, unions
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_star_packings import PREFIX13, POINT7
from order3_prefix_search import test_rows


RESULTS = Path(__file__).with_name("results")
PIVOTS = (41, 44)
NODE_LIMIT = 10_000


def replay():
    rows = test_rows()
    assert len(rows) == 520 and all(y == (i < 52) for i, (_, y) in enumerate(rows))
    bank = tuple(sum(((x >> j) & 1) << i for i, (x, _) in enumerate(rows)) for j in range(26))
    for is_and, a, b in (*PREFIX13, *POINT7):
        bank += (bank[a] & bank[b] if is_and else bank[a] | bank[b],)
    for rank, col in ((9, (bank[19] & bank[32]) | bank[31]), (464, bank[22] | bank[42])):
        assert unions(set(bank) | {w & bank[32] for w in bank})[rank] == col
        bank += (col,)
    assert children(bank)[2514] == bank[12] | bank[13]
    bank += (bank[12] | bank[13],)
    levels = []
    for stage, path in [('fourths', [464, 2514]), ('fifths', [464, 2514, 3535])]:
        word_list = children(bank)
        ledger = json.loads((RESULTS / f'case35-first9-{stage}-0-214.json').read_bytes())
        job, = [j for j in ledger['jobs'] if j['path'] == path]
        assert job['verdict'] == 'COMPLETE' and job['choices_sha256'] == digest(word_list)
        retained = survivors(bank, word_list, 19-len(path))
        assert job['survivors'] == retained and job['count'] == len(word_list)
        levels.append(dict(path=[9, *path], candidates=len(word_list), retained=retained))
        if stage == 'fourths':
            assert retained == [3535] and word_list[3535] == bank[5] | bank[10]
            bank += (word_list[3535],)
    assert not retained
    assert word_list[196] == (bank[2] & bank[15]) | (bank[4] & bank[17])
    # Use just the two negatives in the Lean statement. Try 16 single flags
    # at each and 17 joint flags. Failure to find such cliques leaves this
    # certificate inconclusive, even if a different obstruction exists.
    base_rows = [transpose(bank, i) for i in range(52)]
    base_graphs = []
    for r in PIVOTS:
        n = transpose(bank, 52+r)
        base_graphs.append(tuple(sum(1 << j for j,q in enumerate(base_rows)
                                     if i != j and not (p & q & ~n))
                                 for i,p in enumerate(base_rows)))
    counts = Counter()
    concrete = None
    for rank, word in enumerate(word_list):
        graphs = []
        for r, base in zip(PIVOTS, base_graphs):
            graph = base if word >> (52+r) & 1 else tuple(
                adj & ~(word & FLAGS) if word >> i & 1 else adj for i,adj in enumerate(base))
            graphs.append(graph)
        joint = tuple(a | b for a,b in zip(*graphs))
        packs = []
        for graph, size in zip([*graphs, joint], [16,16,17]):
            status, indices = find_pack(graph, size, NODE_LIMIT)
            if status != 'FOUND':
                counts[status] += 1
                break
            assert len(set(indices)) == size
            assert all(graph[i] >> j & 1 for i,j in combinations(indices,2))
            packs.append(indices)
        else:
            counts['CERTIFIED'] += 1
            if rank == 196:
                concrete = packs
    assert concrete and sum(counts.values()) == len(word_list)
    return dict(levels=levels, pivots=PIVOTS, raw_negative=[rows[52+r][0] for r in PIVOTS],
                nodes_per_clique=NODE_LIMIT, packing_results=dict(counts),
                rank196_flag_indices=concrete)


if __name__ == '__main__':
    print(json.dumps(replay(), separators=(',', ':')))
