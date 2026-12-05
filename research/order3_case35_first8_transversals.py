"""Check the canonical transversals of the fourth OR at ranks (8, 369, 2523)."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import argparse
import json

from order3_case35_first5_rank61_replay import children, digest, survivors, unions
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_star_packings import PREFIX13, POINT7
from order3_prefix_search import test_rows


RESULTS = Path(__file__).with_name('results')


def root_bank():
    rows = test_rows()
    assert len(rows) == 520 and all(y == (i < 52) for i, (_, y) in enumerate(rows))
    bank = tuple(sum(((x >> j) & 1) << i for i, (x, _) in enumerate(rows)) for j in range(26))
    for is_and, a, b in (*PREFIX13, *POINT7):
        bank += ((bank[a] & bank[b]) if is_and else (bank[a] | bank[b]),)
    for rank in (8, 369):
        bank += (unions(set(bank) | {w & bank[32] for w in bank})[rank],)
    return bank


def enumerate_packings(graph, size, node_limit):
    """List every clique of the requested size by distinct increasing branch decisions."""
    nodes = 0
    found = []

    def visit(candidates, selected, needed):
        nonlocal nodes
        nodes += 1
        if nodes > node_limit:
            raise TimeoutError("UNKNOWN: packing enumeration node budget exhausted")
        if not needed:
            found.append(selected)
            return
        while candidates.bit_count() >= needed:
            vertices = (i for i in range(len(graph)) if candidates >> i & 1)
            i = min(vertices, key=lambda v: (candidates & graph[v]).bit_count())
            candidates ^= 1 << i
            visit(candidates & graph[i], selected | (1 << i), needed - 1)

    visit((1 << len(graph)) - 1, 0, size)
    assert len(set(found)) == len(found)
    return found, nodes


def transversal_filter(row_masks, packs, pairs, width):
    ps = row_masks[:52]
    # Enumerate intersections of one selected row per packing. Equal partial
    # intersections have identical completions and may be merged.
    masks = {(1 << width) - 1}
    for _, pack in packs:
        masks = {mask & ps[i] for mask in masks for i in pack}

    def signature(word):
        sig = []
        for pivot, pack in packs:
            hits = [i for i in pack if word >> i & 1]
            if len(hits) != 1 or word >> (52 + pivot) & 1:
                return None
            sig.append(hits[0])
        return tuple(sig)

    canonical = set()
    for mask in masks:
        # Each accepted mask meets its own selected positive rows exactly.
        word = sum((mask & row == mask) << r for r, row in enumerate(row_masks))
        sig = signature(word)
        if sig is not None:
            canonical.add(sig)
    terms = {w for pair in pairs for w in pair}
    signatures = {w: signature(w) for w in terms}
    assert canonical == {sig for sig in signatures.values() if sig is not None}
    disjoint = {tuple(sorted((a, b))) for a, b in combinations(canonical, 2)
                if all(i != j for i, j in zip(a, b, strict=True))}
    retained = [(a, b) for a, b in pairs if signatures[a] is not None and signatures[b] is not None
                and tuple(sorted((signatures[a], signatures[b]))) in disjoint]
    return dict(intersections=len(masks), signatures=len(canonical), disjoint=len(disjoint)), retained


def census():
    bank = root_bank()
    bank += (children(bank)[2523],)
    row_masks = [transpose(bank, i) for i in range(520)]
    ps = row_masks[:52]
    words = children(bank)
    pairs = list(combinations_with_replacement(sorted(canonical_terms(bank)[1]), 2))
    assert {a | b for a, b in pairs} == set(words)
    packs, missing = [], []
    graphs = {}
    for pivot in range(468):
        neg = row_masks[52 + pivot]
        graph = [sum(1 << j for j, y in enumerate(ps) if i != j and not (x & y & ~neg))
                 for i, x in enumerate(ps)]
        status, pack = find_pack(graph, 18, 15000)
        if status == 'UNKNOWN':
            missing.append(pivot)
        if status == 'FOUND':
            assert len(set(pack)) == len(pack) == 18
            assert all(not (ps[i] & ps[j] & ~neg) for i, j in combinations(pack, 2))
            packs.append((pivot, pack))
            graphs[pivot] = graph
    assert packs
    summary, retained = transversal_filter(row_masks, packs, pairs, len(bank))
    terms = {w for pair in pairs for w in pair}
    output = {a | b for a, b in retained}
    # Strengthen the two witnesses to *all* size-18 packings at these pivots.
    # A missing operand yields a clique avoiding its positive support. Joint
    # hits violate disjointness if their shared row belongs to some clique.
    flags = (1 << 52) - 1
    unknown_queries = []
    queries = {}
    def has_pack(pivot, allowed):
        key = (pivot, allowed)
        if key not in queries:
            restricted = [edges & allowed if allowed >> i & 1 else 0
                          for i, edges in enumerate(graphs[pivot])]
            status, witness = find_pack(restricted, 18, 15000)
            if status == 'FOUND':
                assert len(set(witness)) == len(witness) == 18
                assert all(allowed >> i & 1 for i in witness)
                neg = row_masks[52 + pivot]
                assert all(not (ps[i] & ps[j] & ~neg) for i,j in combinations(witness, 2))
            if status == 'UNKNOWN':
                unknown_queries.append([pivot, allowed])
            queries[key] = status
        return queries[key] == 'FOUND'

    participating = {}
    for pivot, graph in graphs.items():
        # In the closed neighborhood of a row, any size-18 clique either
        # contains it or admits it as a replacement for any clique member.
        participating[pivot] = sum(1 << i for i, neighbors in enumerate(graph)
                                   if has_pack(pivot, neighbors | (1 << i)))
    used_terms = {w for pair in retained for w in pair}
    admissible = {w for w in used_terms if all(not has_pack(pivot, flags & ~w)
                                                for pivot in graphs)}
    all_pairs = [(a,b) for a,b in retained if a in admissible and b in admissible
                 and all(not (a & b & seen) for seen in participating.values())]
    all_outputs = {a | b for a,b in all_pairs}
    # Independent check of the induced-clique screen, and a short explicit
    # family of packings sufficient to reproduce it for this operand menu.
    options, census_counts = [], {}
    for pivot, graph in graphs.items():
        packings, nodes = enumerate_packings(graph, 18, 2_000_000)
        census_counts[pivot] = dict(packings=len(packings), nodes=nodes)
        neg = row_masks[52 + pivot]
        for packed in packings:
            indices = [i for i in range(52) if packed >> i & 1]
            assert len(indices) == 18
            assert all(not (ps[i] & ps[j] & ~neg) for i, j in combinations(indices, 2))
            hits = {w: w & packed for w in terms
                    if not w >> (52 + pivot) & 1 and (w & packed).bit_count() == 1}
            good = sum(1 << k for k, (a, b) in enumerate(pairs)
                       if a in hits and b in hits and hits[a] != hits[b])
            options.append((pivot, indices, good))
    pending = (1 << len(pairs)) - 1
    suite = []
    while options:
        best = min(options, key=lambda opt: (pending & opt[2]).bit_count())
        reduced = pending & best[2]
        if reduced == pending:
            break
        suite.append(dict(pivot=best[0], rows=best[1], remaining=reduced.bit_count()))
        pending = reduced
    assert [(a, b) for k, (a, b) in enumerate(pairs) if pending >> k & 1] == all_pairs
    # Exhaust all one- and two-packing subfamilies. Identical pass sets
    # contribute the same constraints, so one representative suffices.
    distinct = {opt[2]: opt for opt in options}
    filters = list(distinct)
    best_two = min((a & b).bit_count() for a, b in combinations_with_replacement(filters, 2))
    best_single = min(a.bit_count() for a in filters)
    if best_two == len(all_pairs) and best_single > best_two:
        a, b = next((a, b) for a, b in combinations(filters, 2) if a & b == pending)
        suite = [dict(pivot=distinct[m][0], rows=distinct[m][1], remaining=k)
                 for m, k in [(a, a.bit_count()), (b, best_two)]]
    if best_single == len(all_pairs):
        pivot, indices, _ = distinct[pending]
        suite = [dict(pivot=pivot, rows=indices, remaining=best_single)]
    assert len(suite) <= 3
    compact, replayed = transversal_filter(row_masks, [(o['pivot'], o['rows']) for o in suite],
                                           pairs, len(bank))
    assert replayed == all_pairs
    path = RESULTS / 'case35-first8-fourths-0-212.json'
    job = next(j for j in json.loads(path.read_bytes())['jobs'] if j['path'] == [369,2523])
    assert len(words) == job['count'] and digest(words) == job['choices_sha256']
    assert job['verdict'] == 'COMPLETE' and survivors(bank, words, 17) == job['survivors']
    assert all(words[i] in all_outputs for i in job['survivors'])
    return dict(path=[8,369,2523], pack_size=18, residual_ors=16, clique_nodes_per_pivot=15000,
                unknown=missing, packings=packs, intersection_masks=summary['intersections'],
                signatures=summary['signatures'], disjoint_pairs=summary['disjoint'], operand_pairs=len(pairs),
                retained_pairs=len(retained), choices=len(words), retained_outputs=len(output),
                induced_queries=len(queries), unknown_induced=unknown_queries,
                participating_rows={n: mask.bit_count() for n, mask in participating.items()},
                enumeration_node_budget=2_000_000, enumeration=census_counts,
                distinct_packing_filters=len(filters), best_single=best_single,
                best_two=best_two, minimum_packing_suite=suite, suite_transversals=compact,
                refined_pairs=len(all_pairs), refined_outputs=len(all_outputs),
                full_screen_survivors=job['survivors'])


def replay_second_root():
    stages = ['rest-thirds-211', 'fourths-0-212', 'fifths-0-212']
    frontier = {(369,): root_bank()}
    report = []
    for stage in stages:
        record = json.loads((RESULTS / f'case35-first8-{stage}.json').read_bytes())
        jobs = {tuple(j['path']): j for j in record['jobs'] if j['path'][0] == 369}
        assert jobs.keys() == frontier.keys()
        following = {}
        count = 0
        for path, bank in frontier.items():
            job = jobs[path]
            words = children(bank)
            assert job['verdict'] == 'COMPLETE' and len(words) == job['count']
            assert digest(words) == job['choices_sha256']
            hits = survivors(bank, words, 19 - len(path))
            assert hits == job['survivors']
            following.update({(*path, k): (*bank, words[k]) for k in hits})
            count += len(words)
        report.append(dict(stage=stage, nodes=len(frontier), outputs=count, retained=len(following)))
        frontier = following
    assert not frontier
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    result = replay_second_root() if parser.parse_args().replay else census()
    print(json.dumps(result, separators=(',', ':')))
