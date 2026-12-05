"""Match the formal fourth-OR packing to the canonical bank and the 520 labeled rows."""
from itertools import combinations
import json
from pathlib import Path

from order3_case35_first10_certify import audit_root
from order3_case35_first5_rank61_replay import children
from order3_case35_grant1584_packing import transpose
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_rank3_third_or import digest

ROOT = Path(__file__).resolve().parent
THEOREM = 'PlaneCase35R209FourthOrPacking'


def replay():
    audit_root(209, 14)
    bank = tuple(parent_pool())
    for a, b in [(36, 37), (11, 42)]:
        bank += (bank[a] | bank[b],)
    third = children(bank)[2711]
    assert third == bank[8] | bank[13]
    bank += (third,)
    words = children(bank)

    proof_file = ROOT / 'results/case35-first14-r209-fourths-proofs-231.jsonl'
    record = next(r for r in map(json.loads, proof_file.read_text().splitlines())
                  if r['path'] == [14, 209, 2711])
    packing = record['packing']
    assert len(bank) == 46 and len(words) == packing['choices'] == 4448
    assert digest(words) == packing['sha256']
    witness = packing['certificates'][0]
    assert witness['seed'] == 0 and witness['pivots'] == [48]
    flags, = witness['flags']
    assert len(flags) == len(set(flags)) == 18 and all(0 <= i < 52 for i in flags)
    rows = [transpose(bank, i) for i in flags]
    pivot = transpose(bank, 52 + 48)
    assert all((a & b & ~pivot) == 0 for a, b in combinations(rows, 2))

    statement = (ROOT / 'statements' / f'{THEOREM}.txt').read_text().strip()
    assert statement.startswith(f'let rows : List Nat := {rows}\n  let pivot : Nat := {pivot}\n')
    source = ROOT.parent / 'lean/PEqualNP/Research' / f'{THEOREM}.lean'
    assert statement in source.read_text()
    flag_mask = sum(1 << i for i in flags)
    covered = sum(bool((w >> (52 + 48)) & 1) or (w & flag_mask).bit_count() <= 1 for w in words)
    assert covered == witness['removed'] == 3699
    print(f'{covered}/{len(words)} fourth wires preserve this 18-flag packing at pivot 48')


if __name__ == '__main__':
    replay()
