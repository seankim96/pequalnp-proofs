"""Emit a Lean signed-dominance certificate for the checkpoint-125 OR(11,43) frontier."""
from collections import Counter, defaultdict
import gzip
import json
import re
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_h19_zero_twelve_certificates import BASE, POS

ROOT = Path(__file__).resolve().parent
STEM = 'case35-h19-11-43-mask0'
NAME = 'PlaneCase35Eleven43SignedWitnesses'


def supplies(donor, target, guard):
    return any((x & target & POS) == (target & POS)
               and ((x & target) >> 52) == (x >> 52) for x in (donor, donor & guard))


def numeral(value):
    # A truth column has ten base-2^52 limbs, one per block of 52 rows.
    digits = []
    while value:
        digits.append(value & POS)
        value >>= 52
    return 'pack [' + ', '.join(map(str, reversed(digits))) + ']'


def replay_source(source, products, ranks):
    """Decode the serialized Lean numerals and audit coverage one bit at a time."""
    section = source.split('private def blocks', 1)[1].split(':=', 1)[1]
    section = section.split('private def dom', 1)[0]

    def unpack(match):
        limbs = [int(x) for x in match[1].split(', ')] if match[1] else []
        if any(n < 0 or n >= 2**52 for n in limbs):
            raise ValueError('invalid 52-bit limb')
        return str(sum(n << (52*i) for i, n in enumerate(reversed(limbs))))

    data = re.sub(r'pack \[([^\]]*)\]', unpack, section).replace('(', '[').replace(')', ']')
    seen = set()
    for a, b, floor, targets in json.loads(data):
        if (a, b, floor) not in ranks or floor < 20:
            raise ValueError('serialized row does not match a verified rank')
        for target in [BASE[3] & BASE[15], *targets]:
            choices = (a, b, a & BASE[32], b & BASE[32])
            if not any(all(not (target >> j & 1) or (w >> j & 1) for j in range(52))
                       and all(not (w >> j & 1) or (target >> j & 1) for j in range(52, 520))
                       for w in choices):
                raise ValueError('no signed cover for serialized target')
        if seen.intersection(targets) or len(set(targets)) != len(targets):
            raise ValueError('duplicate product')
        seen.update(targets)
    if seen != products:
        raise ValueError('serialized products differ from the inherited frontier')


def main():
    output = ROOT / 'results'
    left, right = frontier(output / (STEM+'-postmask-frontier-125.json.gz'),
                           '116279d37d1e008fd80ae55b27a9ba78e57b76659de15788d4e62af7aea5f3ab')
    records = [verify(json.loads(line)) for mode in ('grouped', 'weighted')
               for line in gzip.open(output / f'{STEM}-{mode}-126.jsonl.gz')]
    first, guard = BASE[3] & BASE[15], BASE[32]
    def hit(a, b, t):
        return supplies(a, t, guard) or supplies(b, t, guard)

    groups = defaultdict(list)
    for product in sorted(left | right):
        chosen = max((i for i, (a,b,k) in enumerate(records)
                      if hit(a,b,first) and hit(a,b,product)), key=lambda i: records[i][2])
        groups[chosen].append(product)
    blocks = []
    hist = Counter()
    for i, products in sorted(groups.items()):
        a,b,k = records[i]
        hist[k] += len(products)
        blocks.append(f'({numeral(a)}, {numeral(b)}, {k}, [' +
                      ',\n    '.join(map(numeral,products))+'])')
    definitions = [
        ('pack','List Nat → Nat','fun ds => ds.foldl (fun n d => n * 4503599627370496 + d) 0'),
        ('guard','Nat',numeral(guard)), ('first','Nat',numeral(first)),
        ('blocks','List (Nat × Nat × Nat × List Nat)','[\n  '+',\n  '.join(blocks)+']'),
        ('dom','Nat → Nat → Bool',
         'fun x y => ((x &&& y &&& 4503599627370495) == (y &&& 4503599627370495)) &&\n'
         '      (((x &&& y) >>> 52) == (x >>> 52))'),
        ('hit','Nat → Nat → Nat → Bool',
         'fun a b p => dom a p || dom (a &&& guard) p || dom b p || dom (b &&& guard) p')]
    prop = """∀ row ∈ blocks, 20 ≤ row.2.2.1 ∧ hit row.1 row.2.1 first = true ∧
      ∀ p ∈ row.2.2.2, hit row.1 row.2.1 p = true"""
    statement = ''.join(f'let {n} : {t} := {v}\n' for n,t,v in definitions) + prop+'\n'
    source = 'import Init\n\nnamespace PEqualNP.Research\n\n'
    source += ''.join(f'private def {n} : {t} := {v}\n\n' for n,t,v in definitions)
    source += f'set_option maxRecDepth 8000 in\nset_option maxHeartbeats 8000000 in\ntheorem {NAME} :\n    {prop} := by\n  decide\n\nend PEqualNP.Research\n'
    replay_source(source, left | right, set(records))
    (ROOT / 'statements' / (NAME+'.txt')).write_text(statement)
    (ROOT.parent / 'lean/PEqualNP/Research' / (NAME+'.lean')).write_text(source)
    print('independent / dependent / distinct',len(left),len(right),sum(hist.values()))
    print('source records / selected records / product floors',len(records),len(groups),sorted(hist.items()))


if __name__ == '__main__':
    main()
