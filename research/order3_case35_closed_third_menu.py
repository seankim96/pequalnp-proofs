"""Transfer a pending third OR to a closed third OR of an open second bank."""
from hashlib import sha256
from pathlib import Path
from functools import lru_cache
import argparse
import json
import numpy as np

from order3_case35_grant_search import extend_terms
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_initial_cover import FLAGS
from order3_case35_rank3_third_or import unions
from order3_case35_shared_grant_menu import required
from order3_case35_shared_or_repair import inputs, factors


def menu_index(words):
    raw=b''.join(w.to_bytes(65,'little') for w in words)
    bytes_by_word=np.frombuffer(raw,dtype=np.uint8).reshape(-1,65)
    bits=np.unpackbits(bytes_by_word,axis=1,bitorder='little')
    packed=np.packbits(bits.T,axis=1,bitorder='little')
    return [int.from_bytes(row.tobytes(),'little') for row in packed]


def census(frontier):
    state=json.loads(frontier.read_bytes())
    bank,seconds,pending,_=inputs(frontier)
    terms=canonical_terms(bank)[1]
    blocked={}
    for path in state['next_paths']:
        if len(path) >= 2:
            blocked.setdefault(path[0],set()).add(path[1])
    unexplored={p[0] for p in state['next_paths'] if len(p)==1}
    assert not unexplored.intersection(blocked)
    proved=[]
    for d,unfinished in sorted(blocked.items()):
        if not pending:
            break
        donor=seconds[d]
        grants=unions(extend_terms(terms,donor))
        rows=menu_index(grants)
        legal=((1<<len(grants))-1) ^ sum(1<<i for i in unfinished)

        @lru_cache(maxsize=8192)
        def matching(on,off):
            mask=legal
            for pending_bits,positive in ((on,True),(off,False)):
                while mask and pending_bits:
                    bit=pending_bits & -pending_bits
                    value=rows[bit.bit_length()-1]
                    mask &= value if positive else ~value
                    pending_bits ^= bit
            return mask

        for node,(second,third) in list(pending.items()):
            candidates=matching(*required(bank,second,donor)) & matching(*required(bank,third,donor))
            if candidates:
                idx=(candidates & -candidates).bit_length()-1
                assert idx not in unfinished
                actual=(*bank,donor,grants[idx])
                fs=[factors(actual,w&FLAGS) for w in (second,third)]
                proved.append(dict(path=node,donor=[d,idx],targets=fs))
                del pending[node]
        matching.cache_clear()
    return dict(closed_third_menu=True,frontier=frontier.name,
                frontier_sha256=sha256(frontier.read_bytes()).hexdigest(),
                witnesses=sorted(proved,key=lambda rec:rec['path']),unmatched=sorted(pending))


def audit(path):
    from order3_case35_repair_audit import prepare, read_relative, unions as raw_unions
    cert=json.loads(path.read_bytes())
    state=read_relative(path.parent,cert,'frontier')
    _,bank,seconds,targets,_=prepare(path)
    pending=set(targets)
    checked=set()

    @lru_cache(maxsize=None)
    def grants(root):
        return raw_unions(canonical_terms((*bank,seconds[root]))[1])

    for rec in cert['witnesses']:
        node=tuple(rec['path'])
        root,idx=rec['donor']
        assert node in pending and node not in checked
        assert root in state['remaining_indices'] and [root] not in state['next_paths']
        assert (root,idx) not in pending
        gs=grants(root)
        assert 0 <= idx < len(gs)
        available=(*bank,seconds[root],gs[idx])
        for t,fs in zip(targets[node],rec['targets'],strict=True):
            assert fs and all(type(i) is int and 0 <= i < len(available) for i in fs)
            for k in range(520):
                actual=all(available[i]>>k&1 for i in fs)
                expect=bool(t>>k&1)
                assert actual >= expect if k<52 else actual <= expect
        checked.add(node)
    assert sorted(pending-checked)==list(map(tuple,cert['unmatched']))
    return checked


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('path',type=Path)
    ap.add_argument('--audit',action='store_true')
    a=ap.parse_args()
    if a.audit:
        print(len(audit(a.path)),'transfers replayed')
    else:
        print(json.dumps(census(a.path),separators=(',',':')))
