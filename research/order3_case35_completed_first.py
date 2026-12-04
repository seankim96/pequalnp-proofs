"""Update first-OR representatives from a fully exhausted second frontier."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from order3_case35_first_or_envelopes import dominates
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_rank3_third_or import digest, unions


def advance(previous, completed):
    prior=json.loads(previous.read_bytes())
    closed=json.loads(completed.read_bytes())
    assert closed['assignment']=='L-meta-2625'
    assert not closed['remaining_indices'] and not closed['next_paths']
    bank=tuple(parent_pool())
    def choices(ws):
        return unions(set(ws) | {w & bank[32] for w in ws})
    firsts=choices(bank)
    assert digest(firsts)==prior['first_sha256']==closed['first_choices_sha256']
    rank=closed['first_rank']
    assert rank in prior['representative_indices']
    first=firsts[rank]
    assert int(closed['first_word'],16)==first
    seconds=choices((*bank,first))
    assert len(seconds)==closed['second_choices'] and digest(seconds)==closed['second_choices_sha256']

    # A masked first grant remains legal in either operand of the second OR.
    masked=first & bank[32]
    resolved={i for i in prior['remaining_indices']
              if dominates(first,firsts[i]) or dominates(masked,firsts[i])}
    remaining=[i for i in prior['remaining_indices'] if i not in resolved]
    reps=[i for i in prior['representative_indices'] if i not in resolved]
    conditional=[(u,v) for u,v in prior['conditional_substitutions'] if u not in resolved]
    assert all(v in reps and dominates(firsts[v],firsts[u]) for u,v in conditional)
    assert set(remaining)==set(reps)|{u for u,v in conditional}
    return dict(first_choices=len(firsts),first_sha256=digest(firsts),completed_first=rank,
                newly_closed=sorted(resolved),remaining_indices=remaining,representative_indices=reps,
                conditional_substitutions=conditional,
                input_sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in (previous,completed)})


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('previous',type=Path)
    ap.add_argument('completed',type=Path)
    args=ap.parse_args()
    print(json.dumps(advance(args.previous,args.completed),separators=(',',':')))
