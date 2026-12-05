"""Rebuild the (8,61) bank and apply tight packing operand matching to its third OR."""
import argparse
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json

from order3_case35_first5_rank61_replay import children, digest, survivors, unions
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import find_pack, transpose
from order3_case35_star_packings import PREFIX13, POINT7
from order3_prefix_search import test_rows


def root_bank():
    rows = test_rows()
    assert len(rows) == 520 and all(flag == (i < 52) for i, (_, flag) in enumerate(rows))
    bank = tuple(sum(((x >> j) & 1) << i for i, (x, _) in enumerate(rows)) for j in range(26))
    for is_and, a, b in (*PREFIX13, *POINT7):
        bank += ((bank[a] & bank[b]) if is_and else (bank[a] | bank[b]),)
    for rank, expected in [(8, bank[30] | (bank[19] & bank[32])), (61, bank[12] | bank[42])]:
        menu = unions(set(bank) | {w & bank[32] for w in bank})
        assert menu[rank] == expected
        bank += (expected,)
    return bank


def replay():
    root = root_bank()
    directory = Path(__file__).with_name('results')
    for stage in ('thirds', 'fourths', 'fifths'):
        record = json.loads((directory / f'case35-first8-{stage}-211.json').read_bytes())
        for job in record['jobs']:
            path = job['path']
            if path[0] != 61:
                continue
            bank = root
            for rank in path[1:]:
                bank += (children(bank)[rank],)
            words = children(bank)
            assert job['verdict'] == 'COMPLETE' and len(words) == job['count']
            assert digest(words) == job['choices_sha256']
            assert survivors(bank, words, 19 - len(path)) == job['survivors']
            print(path, len(words), len(job['survivors']))


def census():
    bank = root_bank()
    words = children(bank)
    terms = canonical_terms(bank)[1]
    pairs = list(combinations_with_replacement(sorted(terms), 2))
    assert {a | b for a, b in pairs} == set(words)
    positives = [transpose(bank, i) for i in range(52)]
    options = []
    unknown = []
    for r in range(468):
        pivot = transpose(bank, 52 + r)
        graph = [sum(1 << j for j, q in enumerate(positives) if i != j and not (p & q & ~pivot))
                 for i, p in enumerate(positives)]
        status, flags = find_pack(graph, 19, 15000)
        if status == 'UNKNOWN':
            unknown.append(r)
        if status != 'FOUND':
            continue
        assert len(set(flags)) == len(flags) == 19
        assert all(not (positives[i] & positives[j] & ~pivot) for i, j in combinations(flags, 2))
        mask = sum(1 << i for i in flags)
        good = {k for k, (a, b) in enumerate(pairs)
                if not ((a | b) >> (52 + r) & 1) and (a & mask).bit_count() == 1
                and (b & mask).bit_count() == 1 and (a & mask) != (b & mask)}
        options.append((r, flags, good))
    remaining = set(range(len(pairs)))
    selected = []
    while options:
        best = min(options, key=lambda item: len(remaining & item[2]))
        if remaining <= best[2]:
            break
        options.remove(best)
        remaining &= best[2]
        selected.append(dict(pivot=best[0], packing=best[1], pairs=len(remaining)))
    outputs = {pairs[k][0] | pairs[k][1] for k in remaining}
    ranks = [k for k, w in enumerate(words) if w in outputs]
    directory = Path(__file__).with_name('results')
    record = next(j for j in json.loads((directory / 'case35-first8-thirds-211.json').read_text())['jobs']
                  if j['path'] == [61])
    assert digest(words) == record['choices_sha256'] and record['verdict'] == 'COMPLETE'
    assert set(record['survivors']) <= set(ranks)
    return dict(path=[8, 61], terms=len(terms), pairs=len(pairs), choices=len(words),
                residual_ors=17, budget_per_pivot=15000, unknown=unknown, selected=selected,
                remaining=ranks, full_screen_survivors=record['survivors'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    if parser.parse_args().replay:
        replay()
    else:
        print(json.dumps(census(), separators=(',', ':')))
