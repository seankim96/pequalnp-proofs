"""Independently match candidate truth columns against the checked unmasked third-OR ledgers."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_h19_zero_twelve_certificates import BASE, POS
from order3_case35_masked_certificate_cover import minimum_cover

ROOT = Path(__file__).parent
CASES = {
    124: ((10, 43), 'PlaneCase35Ten43BestFloorSubcovers',
          '6b83cf3dfc75f053353ed42a85d650a0e64d16617d1cd3aa3aecde7cb003b0dc'),
    125: ((11, 36), 'PlaneCase35Eleven36BestFloorSubcovers',
          '49e57f90160f49a8f2d2ea2808ba3fe15a4a2f38c1b28025bee98f80beea595c'),
}


def supplies(donor, target):
    return ((donor & target & POS) == (target & POS) and
            ((donor & target) >> 52) == (donor >> 52))


def eligible(rank, products, pair):
    a, d, floor = rank
    first_and = BASE[3] & BASE[15]
    first_or = BASE[12] | BASE[42]
    wires = [*BASE, first_and, first_or]
    fixed = [*wires, wires[pair[0]] | wires[pair[1]]]
    guard = BASE[32]
    if floor < 20 or not any(supplies(x, first_and) for x in (a,d,a & guard,d & guard)):
        raise ValueError('invalid two-preload rank')
    raw = [*fixed, a, d]
    choices = set(raw) | {w & guard for w in raw}
    return {p for p in products if any(supplies(w,p) for w in choices)}


def main(write_map, singletons, checkpoint=124):
    pair, name, digest = CASES[checkpoint]
    stem = f'case35-h19-{pair[0]}-{pair[1]}-mask0-'

    def load(suffix):
        path = ROOT / 'results' / f'{stem}{suffix}-{checkpoint}.jsonl.gz'
        return list(map(json.loads, gzip.decompress(path.read_bytes()).splitlines()))

    left, right = frontier(ROOT / 'results' / f'{stem}postmask-frontier-{checkpoint-1}.json.gz', digest)
    products = sorted(left | right)
    records = load('grouped') + load('weighted')
    extra = load('target21-seed0') + load(f'target21-seed{checkpoint}')
    targeted_count = len(extra)
    extra.extend(load('rows'))
    row_count = len(extra)
    if checkpoint == 125:
        extra.extend(load('exchange'))
    if singletons:
        extra.extend(load('singletons'))
    with ProcessPoolExecutor(max_workers=3) as workers:
        ranks = list(workers.map(verify, records + extra))
    donors = [eligible(r,products,pair) for r in ranks]
    matrix = []
    augmented = []
    ordinary = []
    stages = Counter()
    catalogue = []
    hist = Counter()
    for p in products:
        before = [i for i in range(len(records)) if p in donors[i]]
        ordinary.append([i+1 for i in before])
        floor = max(ranks[i][-1] for i in before)
        matrix.append([i+1 for i in before if ranks[i][-1] == floor])
        after = max(r[-1] for r, covered in zip(ranks,donors) if p in covered)
        targeted = max(r[-1] for r, covered in zip(ranks[:len(records)+targeted_count],donors) if p in covered)
        reordered = max(r[-1] for r, covered in zip(ranks[:len(records)+row_count], donors) if p in covered)
        stage = (floor, targeted, reordered, after) if checkpoint == 125 else (floor, targeted, after)
        stages[stage] += 1
        augmented.append([i+1 for i,r in enumerate(ranks) if r[-1] == after and p in donors[i]])
        catalogue.append([hex(p), p in left, p in right, floor, after, augmented[-1]])
        hist[floor,after] += 1
    for path, sig in [(ROOT / 'statements' / (name+'.txt'), 'let donors'),
                      (ROOT.parent / 'lean/PEqualNP/Research' / (name+'.lean'), 'private def donors')]:
        data = path.read_text().split(sig,1)[1].split(':=',1)[1].lstrip()
        if json.JSONDecoder().raw_decode(data)[0] != matrix:
            raise ValueError(f'donor matrix mismatch in {path}')
    cover = minimum_cover(map(frozenset,matrix))
    label = 'best-donors-final' if singletons else 'best-donors'
    path = ROOT / 'results' / f'{stem}{label}-{checkpoint}.json.gz'
    payload = json.dumps(catalogue,separators=(',',':')).encode()
    if write_map:
        path.write_bytes(gzip.compress(payload,mtime=0))
    elif gzip.decompress(path.read_bytes()) != payload:
        raise ValueError('best donor map mismatch')
    print('candidate sets / overlap / distinct', len(left),len(right),len(left & right),len(products))
    print('original / new certificates',len(records),len(extra))
    stage_label = 'original / targeted / row order / all floors' if checkpoint == 125 else 'original / targeted / all floors'
    print(stage_label, sorted(stages.items()))
    print('best floor before and after',sorted(hist.items()))
    print('minimum best-floor subcover',len(cover),cover)
    for label, clauses in [('original floor 20',ordinary),('augmented best floors',augmented)]:
        selected = minimum_cover(map(frozenset,clauses))
        assert all(set(selected).intersection(c) for c in clauses)
        print(label, 'minimum cover',len(selected),selected)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-map', action='store_true')
    parser.add_argument('--singletons', action='store_true')
    parser.add_argument('--checkpoint', type=int, choices=sorted(CASES), default=124)
    args = parser.parse_args()
    main(args.write_map, args.singletons, args.checkpoint)
