"""Rebuild the two pivot-48 clause-width certificates from their OR paths."""
import json
from pathlib import Path

from order3_case35_first10_certify import audit_root, children, parent_pool, transpose
from order3_case35_r180_prime_clauses import minimal, wires

ROOT = Path(__file__).resolve().parent
NAME = 'PlaneCase35R372EssentialGrant'


def replay():
    audit_root(372, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37], bank[0] | bank[16])
    grant = children(bank)[2507]
    assert grant == bank[13] | bank[42]
    bank += (grant,)
    positive = [transpose(bank, i) for i in range(52)]
    pivot = transpose(bank, 52 + 48)
    stmt = (ROOT / 'statements' / (NAME + '.txt')).read_text().strip()
    proof = (ROOT.parent / 'lean/PEqualNP/Research' / (NAME + '.lean')).read_text()
    assert stmt in proof and f'#{positive}' in stmt and f':= {pivot}\n' in stmt
    for n, level, width in [(45, 'parent', 19), (46, 'fourths', 18)]:
        record = json.loads((ROOT / 'results' /
                             f'case35-first14-r372-{level}-proofs-235.jsonl').read_text())
        mask = (1 << n) - 1
        edges = [p & ~pivot & mask for p in positive]
        cert = record['packing']['certificates'][0]
        flags = cert['flags'][0]
        assert cert['pivots'] == [48] and len(flags) == width
        assert all(not (edges[a] & edges[b]) for i, a in enumerate(flags) for b in flags[:i])
        clauses = {0}
        for e in sorted(minimal(edges), key=int.bit_count):
            clauses = minimal(c | (1 << k) for c in clauses for k in wires(e))
        best = [c for c in clauses if c.bit_count() == width]
        assert best and min(map(int.bit_count, clauses)) == width
        assert f'#{wires(min(best))}' in proof and f'#{flags}' in proof
        if n == 46:
            assert all(c & (1 << 45) for c in best)
        print(f'{n} available wires: width {width}, {len(best)} minimum clauses.')


if __name__ == '__main__':
    replay()
