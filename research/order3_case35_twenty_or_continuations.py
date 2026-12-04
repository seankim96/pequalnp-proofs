"""Classify next ORs after an arbitrary still-open second grant."""
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from hashlib import sha256
from pathlib import Path
import argparse
import json
import signal

from order3_case35_first_or_batch import timeout_handler
from order3_case35_rank53_third_cover import census

PARENT = Path('research/results/case35-twenty-or-frontier-197.json')


def classify(path, *, seconds=90, first_rank=None):
    signal.signal(signal.SIGALRM, timeout_handler)
    signal.alarm(seconds)
    try:
        second, *tail = path
        rec = census(tail[0] if tail else None, tail[1:], second_rank=second, first_rank=first_rank)
        witnesses = json.dumps(rec['excluded'],separators=(',', ':')).encode()
        return dict(path=path, count=rec['choice_count'], survivors=rec['remaining_indices'],
                    choices_sha256=rec['ordered_choices_sha256'],
                    exclusions_sha256=sha256(witnesses).hexdigest(), verdict='COMPLETE')
    except TimeoutError:
        return dict(path=path, verdict='UNKNOWN')
    finally:
        signal.alarm(0)


def audit_sample(path):
    stage = json.loads(path.read_bytes())
    parent = path.with_name(stage['parent'])
    assert sha256(parent.read_bytes()).hexdigest() == stage['parent_sha256']
    completed = [j for j in stage['jobs'] if j['verdict'] == 'COMPLETE']
    sample = [j for i,j in enumerate(completed) if
              i in (0,len(completed)-1) or i % 64 == 0 or j['path'][0] == 619]
    expected = {tuple(j['path']):j for j in sample}
    for rec in batch([j['path'] for j in sample], seconds=stage['seconds_per_node'], first_rank=stage.get('first_rank')):
        assert rec == expected[tuple(rec['path'])]
    return len(sample)


def batch(paths, *, seconds=90, workers=4, first_rank=None):
    with ProcessPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(partial(classify, seconds=seconds, first_rank=first_rank), paths))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--count', type=int, required=True)
    group = ap.add_mutually_exclusive_group()
    group.add_argument('--parent', type=Path, default=PARENT)
    group.add_argument('--expand', type=Path)
    group.add_argument('--retry', type=Path, help='retry UNKNOWN paths from this pass')
    ap.add_argument('--seconds', type=int, default=90, help='wall-clock budget per path')
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--representatives', type=Path, help='select pending paths from a matching representatives ledger')
    ap.add_argument('--offset', type=int, default=0)
    ap.add_argument('--root', type=int, help='restrict jobs to one second-grant rank')
    ap.add_argument('--max-children', type=int, help='expand only complete nodes with at most this many survivors')
    ap.add_argument('--write', type=Path)
    ap.add_argument('--verify', type=Path)
    args = ap.parse_args()
    if args.seconds < 1 or args.workers < 1:
        ap.error('--seconds and --workers must be positive')
    source = args.retry or args.expand or args.parent
    parent = json.loads(source.read_bytes())
    if args.retry:
        paths = [j['path'] for j in parent['jobs'] if j['verdict'] == 'UNKNOWN']
    elif args.expand:
        paths = [p['path']+[r] for p in parent['jobs'] if p['verdict']=='COMPLETE'
                 and (args.max_children is None or len(p['survivors']) <= args.max_children) for r in p['survivors']]
    else:
        paths = parent.get('next_paths', [[r] for r in parent['remaining_indices']])
    if args.representatives:
        selection=json.loads(args.representatives.read_bytes())
        assert not args.expand and not args.retry
        assert selection['frontier_sha256'] == sha256(source.read_bytes()).hexdigest()
        selected={tuple(p) for p in selection['representatives']}
        assert selected <= set(map(tuple,paths))
        paths=[p for p in paths if tuple(p) in selected]
    if args.root is not None:
        paths = [p for p in paths if p[0] == args.root]
    jobs = batch(paths[args.offset:args.offset + args.count], seconds=args.seconds, workers=args.workers, first_rank=parent.get('first_rank'))
    result = dict(parent=source.name, parent_sha256=sha256(source.read_bytes()).hexdigest(),
                  seconds_per_node=args.seconds, workers=args.workers, jobs=jobs)
    if args.representatives:
        result['representatives']=args.representatives.name
        result['representatives_sha256']=sha256(args.representatives.read_bytes()).hexdigest()
    if 'first_rank' in parent:
        result['first_rank'] = parent['first_rank']
    if args.write:
        args.write.write_text(json.dumps(result,separators=(',', ':'))+'\n')
    if args.verify:
        assert result==json.loads(args.verify.read_bytes())
    print([(j['path'],len(j.get('survivors',[])),j['verdict']) for j in jobs])
