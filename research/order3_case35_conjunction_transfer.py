"""Transfer original-bank OR packings through two grants using signed conjunctions."""
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, combinations_with_replacement
from collections import Counter

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_grant_search import maximal
from order3_case35_initial_cover import FLAGS
from order3_case35_pivot_packings import verify_certificate


def discover(bank, node_cap):
    positives = [transpose(bank, i) for i in range(52)]
    adjacency, single_packs, certs = {}, {}, {}
    stats = Counter()
    for r in range(468):
        negative = transpose(bank, 52 + r)
        graph = [sum(1 << j for j, b in enumerate(positives)
                     if i != j and not (a & b & ~negative))
                 for i, a in enumerate(positives)]
        status, pack = find_pack(graph, 18, node_cap)
        stats["single18_" + status] += 1
        if status != "FOUND":
            continue
        adjacency[r], single_packs[r] = graph, list(pack)
        status, joint = find_pack(graph, 19, node_cap)
        stats["single19_" + status] += 1
        if status == "FOUND":
            certs[str(r)] = dict(single=[[r, list(pack)]], joint=list(joint))
    for r, t in combinations(adjacency, 2):
        if str(r) in certs or str(t) in certs:
            continue
        graph = [a | b for a, b in zip(adjacency[r], adjacency[t], strict=True)]
        status, joint = find_pack(graph, 19, node_cap)
        stats["pair_" + status] += 1
        if status == "FOUND":
            certs[f"{r},{t}"] = dict(single=[[r, single_packs[r]], [t, single_packs[t]]],
                                       joint=list(joint))
    return dict(stats), certs


def allowed(bank, word):
    # The strongest conjunction accepting all positives accepted by this word.
    positive = word & FLAGS
    implied = (1 << 468) - 1
    for column in bank:
        if not positive & ~column:
            implied &= column >> 52
    return ((1 << 468) - 1) & (~implied | (word >> 52))


def count(job):
    bank, first, singles, neighbors, prior_masks = job
    _, terms = canonical_terms((*bank, first))
    seconds = maximal({a | b for a, b in combinations_with_replacement(terms, 2)})
    first_ok = allowed(bank, first)
    active = [(1 << r, partners & first_ok) for r, partners in neighbors.items()
              if first_ok >> r & 1 and partners & first_ok]
    active_prior = [(pivot, rows) for pivot, rows in prior_masks
                    if first & pivot or (first & rows).bit_count() < 2]
    hit = overlap = previous = 0
    for word in seconds:
        good = first_ok & allowed(bank, word)
        transferred = bool(good & singles) or any(good & r and good & partners for r, partners in active)
        old = any(word & pivot or (word & rows).bit_count() < 2 for pivot, rows in active_prior)
        hit += transferred
        previous += old
        overlap += transferred and old
    return [len(seconds), hit, previous, overlap]


def replay(bank, first, ranks, certs, previous):
    singles = 0
    neighbors = {}
    for key, cert in certs.items():
        verify_certificate(bank, cert, 18)
        rows = [r for r, _ in cert['single']]
        assert key == ','.join(map(str, rows))
        if len(rows) == 1:
            singles |= 1 << rows[0]
        else:
            r, s = rows
            neighbors[r] = neighbors.get(r, 0) | (1 << s)
    prior_masks = [(1 << (52+int(r)), sum(1 << i for i in ids)) for r, ids in previous.items()]
    with ProcessPoolExecutor(4) as pool:
        jobs = [(bank, first[r], singles, neighbors, prior_masks) for r in ranks]
        return dict(zip(map(str, ranks), pool.map(count, jobs), strict=True))
