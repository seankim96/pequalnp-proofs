"""Reconstruct and cross-check all 55-row optima and single-row repairs after adding wire 18."""
import argparse
import json
from collections import Counter
from itertools import product
from pathlib import Path

from order3_case35_joint_profile_minimum import (
    ARCHIVES, check_unlisted_suite, count_suites, families, inclusion_minimal, verify_minimum,
)
from order3_case35_two_row_obstructions import NEG, POS, frontier, prefix_sources


def replay(solver):
    directory = Path(__file__).resolve().parent / 'results'
    cert = json.loads((directory / 'case35-h19-joint-tests-91.json').read_text())
    wires = [*cert['wires'], 14, 15, 16, 18]
    groups, comparisons = families(directory, wires)
    old = inclusion_minimal(set.union(*(groups[w] for w in wires[:-1])))
    full = set.union(*groups.values())
    minimal = inclusion_minimal(full)
    obstacle, = set(minimal) - set(old)
    assert set(old) <= set(minimal)

    checkpoint, digest = ARCHIVES[18]
    left, right = frontier(directory / f'case35-h19-18-19-mask2-postmask-frontier-{checkpoint}.json.gz', digest)
    sources = prefix_sources()
    guard = sources[32]
    donors = [*sources, sources[18] | (sources[19] & guard)]
    suppliers = []
    for i, target in enumerate(sorted(left | right)):
        for j, donor in enumerate(donors):
            for k, column in enumerate((donor, donor & guard)):
                if ((POS & target & ~column) | (NEG & column & ~target)) == obstacle:
                    suppliers.append((i, j, k))
    assert suppliers
    print('comparisons / distinct / previous and new minimal masks', comparisons, len(full), len(old), len(minimal))
    print('additional mask / positive and negative rows / suppliers (target, donor, guarded)',
          hex(obstacle), (obstacle & POS).bit_count(), (obstacle & NEG).bit_count(), suppliers)

    fixed = cert['forced']
    previous = json.loads((directory / 'case35-h19-joint-optimal-extensions-93.json').read_text())
    retained, lost = [], set()
    for extension in previous:
        bits = sum(1 << r for r in fixed + extension)
        assert bits.bit_count() == 55 and all(bits & m for m in old)
        if bits & obstacle:
            retained.append(extension)
        else:
            lost.add(frozenset(extension))
    assert len(retained) == 32 and len(lost) == 16
    cert['rows'] = fixed + retained[0]
    assert verify_minimum(cert, full) == 55
    assert count_suites(minimal, fixed, 55) == len(retained)
    path = directory / 'case35-h19-joint-optimal-extensions-95.json'
    assert json.loads(path.read_text()) == retained
    check_unlisted_suite(solver, minimal, fixed, 55, path)

    # Every lost suite is a choice from four pairs plus two common optional rows.
    generated = set()
    destinations = Counter()
    for a, b, c, d in product((25, 27), (198, 200), (295, 496), (412, 414)):
        ext = frozenset((a, b, c, d, 223, 488))
        generated.add(ext)
        neighbors = {frozenset(other) for other in retained if len(ext - set(other)) == 1}
        assert neighbors == {(ext - {a}) | {24}, (ext - {d}) | {402}}
        destinations.update(neighbors)
    assert generated == lost
    print('lost / survivors / distinct single-swap destinations / incoming-degree histogram',
          len(lost), len(retained), len(destinations), sorted(Counter(destinations.values()).items()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', required=True, type=Path)
    replay(parser.parse_args().solver.resolve())
