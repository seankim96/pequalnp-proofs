"""Check a recorded Case 35 subtree using explicit packings and proof-producing SAT."""
import argparse
from functools import partial
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

from order3_case35_first5_rank61_replay import children, unions
from order3_case35_first9_rank464_packings import generate_at, obligations
from order3_case35_grant1584_packing import transpose
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_rank3_third_or import digest
from order3_case35_rank464_cnf import evasion_cnf
from order3_case35_star_packings import PREFIX13, POINT7
from order3_prefix_search import test_rows

ROOT = Path(__file__).resolve().parent

def audit_root(second_rank, first_rank=10):
    rows = test_rows()
    assert len(rows) == 520 and all(label == (i < 52) for i,(_,label) in enumerate(rows))
    bank = tuple(sum(((raw >> j) & 1) << i for i,(raw,_) in enumerate(rows)) for j in range(26))
    for is_and,a,b in (*PREFIX13,*POINT7):
        bank += (bank[a] & bank[b] if is_and else bank[a] | bank[b],)
    assert bank == tuple(parent_pool())
    second_inputs = {32:(42,43), 61:(12,42), 82:(12,0), 162:(0,2), 169:(8,43), 171:(8,42), 174:(8,12), 176:(0,8), 180:(2,8), 209:(11,42), 214:(0,11), 220:(8,11), 367:(16,42), 372:(0,16), 376:(2,16), 377:(8,16), 459:(22,43), 461:(22,42), 464:(12,22), 466:(0,22), 468:(8,22), 472:(2,22), 474:(11,22)}[second_rank]
    first_word = {10:bank[36] | (bank[19] & bank[32]), 12:bank[30] | bank[37], 13:bank[31] | bank[37], 14:bank[36] | bank[37]}[first_rank]
    for rank, expected in [(first_rank, first_word),
                           (second_rank,(bank + (first_word,))[second_inputs[0]] | (bank + (first_word,))[second_inputs[1]])]:
        assert unions(set(bank) | {w & bank[32] for w in bank})[rank] == expected
        bank += (expected,)


def certify(job, first_rank=10):
    path = [first_rank,*job['path']]
    bank = tuple(parent_pool())
    for rank in path:
        menu = (unions(set(bank) | {w & bank[32] for w in bank})
                if len(bank) < 45 else children(bank))
        bank += (menu[rank],)
    words = children(bank)
    assert digest(words) == job['choices_sha256'] and len(words) == job['count']
    assert job['verdict'] == 'COMPLETE'
    d = generate_at(bank,words,path)
    positive = [transpose(bank,i) for i in range(52)]
    negative = [transpose(bank,52+r) for r in range(468)]
    for c in d['certificates']:
        obligations(positive,negative,c['pivots'],c['flags'],20-len(path))
    targets = job['survivors']
    cnf = evasion_cnf(bank,d['certificates'],[words[r] for r in targets])
    record = dict(path=path,targets=targets,packing=d,cnf_sha256=sha256(cnf.encode()).hexdigest(),
                  header=cnf.splitlines()[0],sat_seconds=120,lrat_seconds=90)
    with TemporaryDirectory() as folder:
        f = Path(folder)/'case.cnf'
        proof = f.with_suffix('.lrat')
        f.write_text(cnf)
        try:
            sat = subprocess.run(['cadical','-q','--lrat',f,proof],timeout=120,capture_output=True)
            if sat.returncode==20:
                v = subprocess.run(['lean','--run',ROOT/'CheckCase35LRAT.lean',f,proof],
                                   timeout=90,capture_output=True,check=True)
                record.update(verdict='UNSAT',lrat_sha256=sha256(proof.read_bytes()).hexdigest(),
                              checked=v.stdout.decode().strip())
            elif sat.returncode==10:
                record['verdict']='SAT'
            else:
                raise RuntimeError((sat.returncode,sat.stderr))
            controls = []
            for rank in targets:
                fixed = evasion_cnf(bank,d['certificates'],[],fixed=words[rank])
                f.write_text(fixed)
                try:
                    positive_control = subprocess.run(['cadical','-q',f],timeout=120,capture_output=True)
                except subprocess.TimeoutExpired:
                    controls.append(dict(rank=rank,verdict='UNKNOWN'))
                    continue
                if positive_control.returncode != 10:
                    raise RuntimeError(('unexpected positive control result',rank,positive_control.returncode))
                model = {int(x) for line in positive_control.stdout.decode().splitlines()
                         if line.startswith('v ') for x in line[2:].split() if int(x)}
                clauses = fixed.splitlines()[1:]
                assert not any(-x in model for x in model)
                assert all(any(int(x) in model for x in clause.split()[:-1]) for clause in clauses)
                controls.append(dict(rank=rank,verdict='SAT',cnf_sha256=sha256(fixed.encode()).hexdigest()))
            record['controls'] = controls
        except subprocess.TimeoutExpired:
            record['verdict']='UNKNOWN'
    return record

if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--second-rank', type=int, choices=[32,61,82,162,169], default=61)
    parser.add_argument('--first-rank', type=int, choices=[10,12,13,14], default=10)
    args = parser.parse_args()
    rank = args.second_rank
    audit_root(rank, args.first_rank)
    ledger_prefix, run, depth = {
        (14, 169): ('case35-first14-r169', 225, 2),
        (14, 162): ('case35-first14-r162', 224, 2),
        (14, 82): ('case35-first14-r82', 223, 2),
        (14, 61): ('case35-first14-r61', 222, 3),
        (14, 32): ('case35-first14-r32', 221, 2),
        (10, 61): ('case35-first10', 215, 3),
        (10, 82): ('case35-first10-r82', 216, 2),
        (13, 82): ('case35-first13-r82', 220, 2),
        (13, 61): ('case35-first13-r61', 219, 3),
        (12, 61): ('case35-first12-r61', 217, 3),
        (12, 82): ('case35-first12-r82', 218, 2),
    }[args.first_rank, rank]
    levels = ['thirds', 'fourths', 'fifths'][:depth]
    name = ledger_prefix + '-{}-' + str(run) + '.json'
    jobs = []
    pending = {(rank,)}
    for level in levels:
        stage = json.loads((ROOT/'results'/name.format(level)).read_bytes())
        assert stage['first_rank'] == args.first_rank
        paths = [tuple(job['path']) for job in stage['jobs']]
        assert set(paths) == pending and len(paths) == len(pending)
        pending = {(*path, child) for path, job in zip(paths, stage['jobs'])
                   for child in job['survivors']}
        jobs.extend(stage['jobs'])
    assert not pending
    with ProcessPoolExecutor(max_workers=3) as pool:
        for record in pool.map(partial(certify, first_rank=args.first_rank), jobs):
            print(json.dumps(record,separators=(',',':')),flush=True)
