"""Maximum packing width at each cardinality, splitting disconnected residual graphs."""
from functools import lru_cache

from scipy.sparse.csgraph import connected_components


def width_profile(flags, weights):
    n = len(weights)
    count, labels = connected_components(flags == 0)
    conflicts = [sum(1 << j for j in range(n) if i != j and not flags[i,j]) for i in range(n)]

    def merge(a, b):
        out = [(-1, 0)] * (len(a) + len(b) - 1)
        for i, (wa, ma) in enumerate(a):
            for j, (wb, mb) in enumerate(b):
                if wa + wb > out[i+j][0]:
                    out[i+j] = (wa + wb, ma | mb)
        return tuple(out)

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return ((0, 0),)
        seed = mask & -mask
        component = seed
        todo = seed
        indices = []
        while todo:
            bit = todo & -todo
            todo ^= bit
            v = bit.bit_length() - 1
            indices.append(v)
            add = conflicts[v] & mask & ~component
            component |= add
            todo |= add
        if component != mask:
            return merge(solve(component), solve(mask ^ component))
        v = max(indices, key=lambda i: (conflicts[i] & mask).bit_count())
        bit = 1 << v
        rest = mask ^ bit
        out = list(solve(rest))
        for k, (w, rows) in enumerate(solve(rest & ~conflicts[v]), 1):
            entry = (w + weights[v], rows | bit)
            if k == len(out):
                out.append(entry)
            elif entry[0] > out[k][0]:
                out[k] = entry
        return tuple(out)

    answer = ((0, 0),)
    for c in range(count):
        mask = sum(1 << i for i in range(n) if labels[i] == c)
        answer = merge(answer, solve(mask))
        solve.cache_clear()
    return [(w, tuple(i for i in range(n) if rows >> i & 1)) for w,rows in answer]
