"""Measure when both granted OR words are necessary for a single-pivot optimum."""
from collections import Counter
from hashlib import sha256

from order3_case35_initial_cover import FLAGS, cover_solver


def cooperation(bank, first, choices, replay=False):
    counts = Counter()
    maximum_gain = 0
    example = None
    threshold_ranks = set()
    digest = sha256()
    for n in range(468):
        clean = 1 << (52 + n)
        old = cover_solver(bank, n)
        original = old(FLAGS)
        after_first = FLAGS & ~first
        one = original if first & clean else min(original, 1 + old(after_first))
        # An ineligible wire and a wire covering no positives are equivalent.
        cache = {}
        for rank, second in enumerate(choices):
            support = 0 if second & clean else second & FLAGS
            if support not in cache:
                two = min(original, 1 + old(FLAGS & ~support))
                separate = min(one, two)
                both = separate if first & clean or not support else min(
                    separate, 2 + old(after_first & ~support))
                if replay:
                    assert both == cover_solver((*bank, first, second), n)(FLAGS)
                cache[support] = (separate, both)
            separate, optimum = cache[support]
            # Entries are minimum *term* counts without and with cooperation.
            digest.update(bytes((separate, optimum)))
            gain = separate - optimum
            counts[gain] += 1
            if gain > maximum_gain:
                maximum_gain = gain
                example = dict(negative=n, second=rank, at_most_one=separate, both=optimum)
            if optimum <= 18 < separate:
                threshold_ranks.add(rank)
                counts['crossings'] += 1
    return dict(shape=[468, len(choices)], term_pairs_sha256=digest.hexdigest(),
                gain_histogram={str(g): counts[g] for g in range(maximum_gain + 1)},
                maximum_gain_example=example, threshold_entries=counts['crossings'],
                threshold_second_ranks=len(threshold_ranks))
