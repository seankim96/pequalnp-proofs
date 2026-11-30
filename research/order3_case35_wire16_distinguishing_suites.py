"""Replay the wire-16 requirement and count the shortest suites that it excludes."""
import argparse
import json
from pathlib import Path

from order3_case35_joint_profile_minimum import (
    ARCHIVES, check_unlisted_suite, count_suites, families, inclusion_minimal, verify_minimum,
)
from order3_case35_two_row_obstructions import NEG, POS, frontier, prefix_sources


def run(solver):
    directory = Path(__file__).resolve().parent / 'results'
    parent = json.loads((directory / 'case35-h19-joint-tests-91.json').read_text())
    old_wires = [*parent['wires'], 14, 15]
    groups, comparisons = families(directory, [*old_wires, 16])
    previous = inclusion_minimal(set.union(*(groups[w] for w in old_wires)))
    current = inclusion_minimal(set(previous) | groups[16])
    obstacle, = set(current) - set(previous)
    assert set(previous) <= set(current)
    print('physical comparisons / old and new minimal masks / positive and negative obstacle rows',
          comparisons, len(previous), len(current), (obstacle & POS).bit_count(),
          (obstacle & NEG).bit_count())

    path = directory / 'case35-h19-joint-optimal-extensions-93.json'
    extensions = json.loads(path.read_text())
    forced = parent['forced']
    parent['rows'] = forced + extensions[0]
    assert verify_minimum(parent, set.union(*groups.values())) == 55
    unique = set()
    for extra in extensions:
        suite = sum(1 << r for r in forced + extra)
        assert suite.bit_count() == 55 and all(mask & suite for mask in current)
        unique.add(suite)
    assert len(unique) == len(extensions) == 48
    assert count_suites(previous, forced, 55) == len(unique)
    check_unlisted_suite(solver, previous, forced, 55, path)

    checkpoint, digest = ARCHIVES[16]
    archive = directory / f'case35-h19-16-19-mask2-postmask-frontier-{checkpoint}.json.gz'
    left, right = frontier(archive, digest)
    wires = prefix_sources()
    guard = wires[32]
    ports = [*wires, wires[16] | (wires[19] & guard)]
    origins = []
    for index, target in enumerate(sorted(left | right)):
        for donor, column in enumerate(ports):
            for masked, output in enumerate((column, column & guard)):
                mismatch = (POS & target & ~output) | (NEG & output & ~target)
                if mismatch == obstacle:
                    origins.append((index, donor, masked))
    assert origins == [(108, 27, 0)]
    print('minimal added mask / originating triples (target index, donor index, masked)',
          hex(obstacle), origins)

    separating = [*range(24), *range(26, 52), 53, 254, 323, 408, 484, 512]
    bits = sum(1 << r for r in separating)
    assert bits.bit_count() == 56 and not bits & obstacle and all(bits & m for m in previous)
    projected = inclusion_minimal(mask & ~obstacle for mask in previous)
    mandatory = [m.bit_length() - 1 for m in projected if m.bit_count() == 1]
    # A minimum cover of the projected requirements cannot spend a row on
    # the obstacle: deleting that row would still cover the projection at 55.
    total = count_suites(projected, mandatory, 56)
    assert total == 1_857_295
    print('minimum distinguishing size / count', 56, total)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', required=True, type=Path)
    run(parser.parse_args().solver.resolve())
