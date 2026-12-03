"""Transfer exclusions to other first-OR grants using conjunctions on all 520 rows."""
from order3_case35_initial_cover import FLAGS


def signed_replacements(prefix, grants, excluded, candidates):
    """Return (candidate, excluded donor, prefix factors), with no circular donors."""
    negatives = ((1 << 520) - 1) ^ FLAGS
    donors = sorted(excluded)
    for i in sorted(candidates):
        target = grants[i]
        positives = FLAGS & target
        factors = [j for j, wire in enumerate(prefix) if positives & ~wire == 0]
        for donor in donors:
            word = grants[donor]
            if positives & ~word:
                continue
            # Only factors containing all required positives can participate.
            # Keep each factor that removes a still-forbidden negative.
            extra = negatives & word & ~target
            used = []
            for j in factors:
                if extra & ~prefix[j]:
                    used.append(j)
                    extra &= prefix[j]
            if extra == 0:
                yield i, donor, used
                break


def check_replacement(prefix, grants, target, donor, factors):
    """Replay the actual AND term row by row without bitset dominance shortcuts."""
    for row in range(520):
        wanted = (grants[target] >> row) & 1
        supplied = (grants[donor] >> row) & 1 and all(
            (prefix[j] >> row) & 1 for j in factors
        )
        if (row < 52 and wanted > supplied) or (row >= 52 and supplied > wanted):
            return False
    return True
