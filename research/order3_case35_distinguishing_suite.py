"""Replay the least test-suite size at which the wire-14 frontier excludes an old suite."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json

from order3_case35_joint_profile_minimum import families, inclusion_minimal, count_suites, ARCHIVES
from order3_case35_two_row_obstructions import NEG, POS, frontier, prefix_sources

def count_minimal_covers(masks, allowed, size):
    # At the minimum, two interchangeable rows cannot both occur.
    # Branch on the first chosen profile in an uncovered requirement.
    freq = Counter(sum(1 << i for i, mask in enumerate(masks) if mask >> r & 1)
                   for r in range(520) if allowed >> r & 1)
    profiles = sorted(set(freq) - {0})
    choices = [sum(1 << j for j, p in enumerate(profiles) if p >> i & 1)
               for i in range(len(masks))]
    @lru_cache(maxsize=200000)
    def count(missing, available, k):
        if not missing:
            return int(k == 0)
        if not k:
            return 0
        options = min((c & available for i, c in enumerate(choices) if missing >> i & 1),
                      key=int.bit_count)
        total = 0
        while options:
            bit = options & -options
            options ^= bit
            available ^= bit
            p = profiles[bit.bit_length() - 1]
            total += freq[p] * count(missing & ~p, available, k - 1)
        return total
    return count((1 << len(masks)) - 1, (1 << len(profiles)) - 1, size)


root = Path(__file__).resolve().parent
directory = root / 'results'
parent = json.loads((directory / 'case35-h19-joint-tests-91.json').read_text())
groups, count = families(directory, [*parent['wires'], 14])
previous = inclusion_minimal(set.union(*(groups[w] for w in parent['wires'])))
current = inclusion_minimal(set(previous) | groups[14])
obstacle, = set(current) - set(previous)
assert set(previous) <= set(current)

proof = (root.parent / 'lean/PEqualNP/Research/PlaneCase35FirstDistinguishingSuite.lean').read_text()
def literal(name):
    data = proof.split(f'let {name} : List Nat := [', 1)[1].split(']', 1)[0]
    return tuple(int(token.strip(), 16) for token in data.split(','))

assert previous == literal('raw')
assert obstacle == int(proof.split('let obstacle : Nat := ', 1)[1].splitlines()[0], 16)
projected = inclusion_minimal(mask & ~obstacle for mask in previous)
assert projected == literal('projected')
print('comparisons / previous / current / projected minimal masks', count, len(previous), len(current), len(projected))
print('single new requirement: positive and negative row counts',
      (obstacle & POS).bit_count(), (obstacle & NEG).bit_count())

checkpoint, digest = ARCHIVES[14]
left, right = frontier(directory / f'case35-h19-14-19-mask2-postmask-frontier-{checkpoint}.json.gz', digest)
wires = prefix_sources()
guard = wires[32]
donors = [*wires, wires[14] | (wires[19] & guard)]
comparisons = []
for target_index, target in enumerate(sorted(left | right)):
    for donor_index, donor in enumerate(donors):
        for masked, value in enumerate((donor, donor & guard)):
            mismatch = (POS & target & ~value) | (NEG & value & ~target)
            if mismatch == obstacle:
                comparisons.append((target_index, donor_index, masked))
assert comparisons
print('new requirement supplied by (target, donor, mask)', comparisons)
extensions = json.loads((directory / 'case35-h19-joint-optimal-extensions-90.json').read_text())
for extension in extensions:
    suite = sum(1 << r for r in parent['forced'] + extension)
    assert suite.bit_count() == 55 and all(suite & m for m in current)
print('retained minimum suites', len(extensions))

# At the proved minimum, an unused row could be removed to make a smaller suite.
# Thus every row of a size-56 cover of the projected masks avoids the obstacle.
forced = [m.bit_length() - 1 for m in projected if m.bit_count() == 1]
assert sum(1 << r for r in forced) == POS & ~obstacle
fixed = sum(1 << r for r in forced)
residual = [m for m in projected if not m & fixed]
profile_total = count_minimal_covers(residual, NEG & ~obstacle, 56 - len(forced))
assert profile_total == count_suites(projected, forced, 56)
print('size-56 suites excluded', profile_total)
