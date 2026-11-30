"""Check which 55-row suites survive the wire-15 extension and locate each failure."""
import argparse
import ast
import json
from pathlib import Path

from order3_case35_joint_profile_minimum import (
    ARCHIVES, NEG, POS, check_extensions, check_unlisted_suite, count_suites,
    families, frontier, inclusion_minimal, prefix_sources, verify_minimum,
)


def run(solver):
    directory = Path(__file__).resolve().parent / 'results'
    wires = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15]
    branches, comparisons = families(directory, wires)
    occupied = 0
    packing = []
    for requirement in inclusion_minimal(branches[15]):
        if not occupied & requirement:
            occupied |= requirement
            packing.append(requirement)
    assert len(packing) == 46
    print('disjoint physical mismatch masks', len(packing), flush=True)
    previous = set.union(*(branches[k] for k in wires[:-1]))
    current = previous | branches[15]
    old_masks = set(inclusion_minimal(previous))
    masks = set(inclusion_minimal(current))
    assert old_masks <= masks and len(masks - old_masks) == 1
    extra, = masks - old_masks
    assert extra & POS == 0
    print('physical comparisons / distinct masks / minimal / additional negative rows',
          comparisons, len(current), len(masks), extra.bit_count(), flush=True)

    cert = json.loads((directory / 'case35-h19-joint-tests-91.json').read_text())
    forced = cert['forced']
    path = directory / 'case35-h19-joint-optimal-extensions-93.json'
    survivors = json.loads(path.read_text())
    cert['rows'] = forced + survivors[0]
    optimum = verify_minimum(cert, current)
    count = count_suites(masks, forced, optimum)
    check_extensions(path, branches, masks, forced, optimum, count)
    prior = json.loads((directory / 'case35-h19-joint-optimal-extensions-90.json').read_text())
    assert all(all(sum(1 << j for j in forced + ext) & m for m in old_masks) for ext in prior)
    lost = [ext for ext in prior if not sum(1 << j for j in forced + ext) & extra]
    assert [ext for ext in prior if ext not in lost] == survivors
    proof = directory.parents[1] / 'lean/PEqualNP/Research/PlaneCase35WireFifteenSingleSwap.lean'
    text = proof.read_text()
    mask_text = text.split('let masks : List Nat := ', 1)[1].split('\n    let suites', 1)[0]
    suite_text = text.split('let suites : List (List Nat) := ', 1)[1].split('\n    let bits', 1)[0]
    assert tuple(ast.literal_eval(mask_text)) == inclusion_minimal(current)
    assert ast.literal_eval(suite_text) == [sorted(forced + e) for e in lost]
    print('previous / retained / lost', len(prior), count, len(lost), flush=True)

    checkpoint, digest = ARCHIVES[15]
    a, b = frontier(directory / f'case35-h19-15-19-mask2-postmask-frontier-{checkpoint}.json.gz', digest)
    donors = prefix_sources()
    guard = donors[32]
    donors.append(donors[15] | (donors[19] & guard))
    for ext in lost:
        selected = sum(1 << j for j in forced + ext)
        missed = []
        for i, target in enumerate(sorted(a | b)):
            for j, donor in enumerate(donors):
                for flag, output in enumerate((donor, donor & guard)):
                    mismatch = (POS & target & ~output) | (NEG & output & ~target)
                    if not mismatch & selected:
                        assert mismatch & extra == extra
                        missed.append((i, j, flag))
        assert missed == [(i, 32, flag) for i in (5, 13, 72, 96) for flag in (0, 1)]
        for i in (5, 13, 72, 96):
            target = sorted(a | b)[i]
            assert (POS & target & ~guard) | (NEG & guard & ~target) == extra
        repairs = [other for other in survivors if len(set(ext) - set(other)) == 1]
        assert {(frozenset(ext) - set(s), frozenset(s) - set(ext)) for s in repairs} == {
            (frozenset({154}), frozenset({replacement})) for replacement in (198, 200)
        }
        print('lost extension / physical misses (sorted target, donor, guarded) / single swaps',
              ext, missed, len(repairs), flush=True)
    if solver is not None:
        check_unlisted_suite(solver.resolve(), masks, forced, optimum, path)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    run(parser.parse_args().solver)
