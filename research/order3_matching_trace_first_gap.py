"""Count optimal and one-above-optimal subsets of canonical matching traces."""
from collections import Counter
from math import comb


def choices(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def two_costs(weights):
    """Track the two smallest distinct weight sums and their multiplicities for each size."""
    best = [{0: 1}]
    for w in weights:
        best.append({})
        for k in reversed(range(1, len(best))):
            counts = Counter(best[k])
            for v, n in best[k - 1].items():
                counts[v + w] += n
            best[k] = {v: counts[v] for v in sorted(counts)[:2]}
    return best


def main():
    for edge, mask, deficit in [(False, 255, 140), (True, 250, 216)]:
        weights = [(w & mask).bit_count() for w in range(256)
                   if not edge or not (w & 4) or w & 1]
        freq = Counter(weights)
        light = sum(freq[w] for w in range(4))
        plateau = freq[4]
        costs = two_costs(weights)
        for k in range(light, light + plateau + 1):
            t = k - light
            # Gap one either omits one weight-three word, or selects one weight-five word.
            near = freq[3] * choices(plateau, t + 1) + freq[5] * choices(plateau, t - 1)
            optimum = 4 * k - deficit
            assert costs[k] == {optimum: choices(plateau, t), optimum + 1: near}
        print('mask / light / plateau / weight 3 / weight 5 / checked sizes',
              mask, light, plateau, freq[3], freq[5], plateau + 1)
        print('k=146 sorted (weight, subset count)', sorted(costs[146].items()))


if __name__ == '__main__':
    main()
