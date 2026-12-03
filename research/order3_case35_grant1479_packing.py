"""Rebuild the concrete Lean packing and test it on every next-OR representative."""
from functools import lru_cache, reduce
from hashlib import sha256
from operator import and_
from itertools import combinations, combinations_with_replacement
import gzip
import json
from pathlib import Path

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant_search import maximal
from order3_case35_h19_masked_point_pairs import parent_pool
from order3_case35_initial_cover import FLAGS, cover_solver


PARENT = Path("research/results/case35-residual-factors-167.json.gz")
PACKED = [4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 27, 28, 30, 32]
PIVOTS = [46, 48, 299, 306]


SINGLE_PACKINGS = {
    46: [1, 9, 14, 16, 17, 4, 8, 51, 25, 30, 34, 11, 41, 31, 20, 10, 44, 19],
    48: [1, 12, 8, 16, 18, 20, 14, 43, 24, 30, 49, 15, 31, 4, 13, 34, 44, 19],
    299: [0, 4, 22, 36, 9, 5, 37, 33, 46, 6, 12, 39, 48, 40, 7, 28, 45, 16],
    306: [0, 20, 5, 37, 32, 23, 28, 38, 40, 46, 8, 21, 22, 12, 39, 48, 45, 16],
}


def row_values(bank, rows):
    return [sum(((w >> r) & 1) << i for i, w in enumerate(bank)) for r in rows]


def classify():
    d = json.loads(gzip.decompress(PARENT.read_bytes()))
    raw = gzip.decompress(Path(d["parent_archive"]).read_bytes())
    assert sha256(raw).hexdigest() == d["parent_inflated_sha256"]
    assert 1479 in d["remaining_indices"]
    base = (*parent_pool(), int(json.loads(raw)[1479], 16))
    assert len(base) == 44 and max(cover_solver(base,r)(FLAGS) for r in range(468)) == 18
    _, terms = canonical_terms(base)
    ranked = maximal({a | b for a,b in combinations_with_replacement(terms, 2)})
    ref = ranked[0]
    a,b = next((a,b) for a,b in combinations_with_replacement(sorted(terms),2) if a|b == ref)
    roots = [cover_solver(base, r) for r in PIVOTS]
    assert all(s(FLAGS)==18 for s in roots)
    pos_mask = sum(1<<j for j in PACKED)
    neg_indices = [52+r for r in PIVOTS]
    neg_mask = sum(1<<j for j in neg_indices)
    fits, transferable, four_tight = [], [], []
    for i,z in enumerate(ranked):
        # The extra wire can either be unused, or pay one term and cover its flags.
        if any(not (z>>r & 1) and s(FLAGS & ~z)<17 for r,s in zip(neg_indices,roots)):
            continue
        four_tight.append(i)
        bank = (*base, z)
        positives = row_values(bank, PACKED)
        negatives = row_values(bank, neg_indices)
        if not all(any((x&y)&~n==0 for n in negatives) for x,y in combinations(positives,2)):
            continue
        fits.append(i)
        if not(z & ~ref & pos_mask or ref & ~z & neg_mask):
            transferable.append(i)
    # Independently build the pair witnesses from individual old-wire values.
    # A new wire can remove a witness only when both flags use it.
    witnesses = {}
    for x,y in combinations(PACKED,2):
        common = [w for w in base if (w>>x)&1 and (w>>y)&1]
        witnesses[x,y] = [r for r in neg_indices if all(w>>r & 1 for w in common)]
    replay = []
    for i,z in enumerate(ranked):
        if any(cover_solver((*base,z),r)(FLAGS) != 18 for r in PIVOTS):
            continue
        if all(any(not (z>>x & z>>y & 1) or z>>r & 1 for r in rs)
               for (x,y),rs in witnesses.items()):
            replay.append(i)
    # These explicit 18-flag packings independently force the OR budget
    # to be tight without an exact-cover solver on any qualifying rank.
    def packing_holds(bank, r, flags):
        assert len(flags) == len(set(flags)) == 18 and all(0 <= f < 52 for f in flags)
        mask = sum(1 << f for f in flags)
        return all(w >> (52+r) & 1 or (w & mask).bit_count() <= 1 for w in bank)

    assert all(packing_holds(base, r, fs) for r,fs in SINGLE_PACKINGS.items())
    packed_tight = [i for i in fits if all(packing_holds([ranked[i]],r,fs)
                                            for r,fs in SINGLE_PACKINGS.items())]
    @lru_cache(None)
    def adapt(r, extra):
        # Incompatibility graph for positive flags on this one pivot.
        support = [w & FLAGS for w in base if not (w >> (52+r)) & 1] + [extra]
        adj = [FLAGS & ~(1 << f) for f in range(52)]
        for t in support:
            for f in range(52):
                if t >> f & 1:
                    adj[f] &= ~t
        nodes = 0

        def pick(mask, need):
            nonlocal nodes
            nodes += 1
            if not need:
                return []
            while mask.bit_count() >= need and nodes < 250:
                f = max((k for k in range(52) if mask >> k & 1),
                        key=lambda k: (mask & adj[k]).bit_count())
                mask ^= 1 << f
                tail = pick(mask & adj[f], need-1)
                if tail is not None:
                    return [f, *tail]
            return None

        return pick(FLAGS, 18)

    alternatives = {}
    certified = []
    for i in fits:
        bank = (*base, ranked[i])
        for r,default in SINGLE_PACKINGS.items():
            if packing_holds(bank, r, default):
                continue
            w = ranked[i] & FLAGS
            replacement = adapt(r, w)
            if replacement is None:
                break
            assert packing_holds(bank, r, replacement)
            alternatives[f"{r}/{w:x}"] = replacement
        else:
            certified.append(i)
    assert 0 in packed_tight
    assert fits == replay
    assert 0 in transferable
    operand_factors = [[i for i,w in enumerate(base) if t & ~w == 0] for t in (a,b)]
    assert all(f and reduce(and_, (base[i] for i in f)) == t for f,t in zip(operand_factors,(a,b)))
    bank = (*base,ref)
    assert all(cover_solver(bank,r)(FLAGS)==18 for r in PIVOTS)
    exact_flags = [4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 28, 30, 37, 39, 44, 46, 47, 0, 7, 40, 10, 19, 24, 32, 48]
    exact_terms = [[13], [1, 14], [2, 14], [4, 14], [2, 34], [3, 28], [11, 15], [3, 16], [4, 16], [6, 16], [12, 16], [36], [4, 39], [1, 18], [6, 18], [8, 18], [19], [3, 20], [8, 20], [21], [5], [9, 43], [12, 43], [10], [23], [33], [42], [11, 24], [12, 24], [25]]
    all_positive = row_values(bank, range(52))
    negative = row_values(bank, neg_indices)
    assert len(exact_flags) == len(set(exact_flags)) == len(exact_terms) == 30
    assert all(any(all_positive[i] & all_positive[j] & ~n == 0 for n in negative)
               for i,j in combinations(exact_flags,2))
    term_masks = [reduce(and_, (bank[i] for i in fs)) for fs in exact_terms]
    assert all(not t & neg_mask for t in term_masks)
    assert all(any(t >> f & 1 for t in term_masks) for f in range(52))
    # Ignore the new wire when selecting all but one packed flag. For any
    # pair in this smaller packing it cannot be true on both rows.
    thinned = []
    for i in four_tight:
        z = ranked[i]
        cold = [f for f in exact_flags if not z >> f & 1]
        hot = [f for f in exact_flags if z >> f & 1]
        chosen = (cold + hot[:1])[:19]
        if len(chosen) == 19:
            pos = row_values((*base, z), chosen)
            neg = row_values((*base, z), neg_indices)
            assert all(any(x & y & ~n == 0 for n in neg) for x,y in combinations(pos,2))
            thinned.append(i)
    ranking = json.dumps(list(map(hex, ranked)), separators=(',',':')).encode()
    return dict(first_grant=1479,exact_flags=exact_flags,exact_terms=exact_terms,
                full_positive_masks=all_positive,second_grants=len(ranked),ranking_sha256=sha256(ranking).hexdigest(),
                reference=hex(ref),operand_factors=operand_factors,operand_terms=[hex(a),hex(b)],positive_rows=PACKED,
                negative_rows=PIVOTS,positive_masks=row_values(bank,PACKED),
                negative_masks=row_values(bank,neg_indices),pairwise_ranks=fits,
                signed_transfer_ranks=transferable,single_row_packings=SINGLE_PACKINGS,
                four_tight_ranks=four_tight,thinned_ranks=thinned,
                fixed_packing_ranks=packed_tight,alternate_packings=alternatives,
                packing_node_limit=250,ranks_with_explicit_tight_packings=certified)


if __name__ == "__main__":
    print(json.dumps(classify(), separators=(',',':')))
