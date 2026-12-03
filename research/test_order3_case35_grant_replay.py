"""Exhaustively check the small-bank branch with no tight pivot."""
from functools import reduce
from itertools import combinations_with_replacement
from operator import and_
import unittest

from order3_case35_delayed_or_cover import add_generator
from order3_case35_grant_replay import direct_children


class NoTightPivotTest(unittest.TestCase):
    def test_three_generators_on_two_positive_and_two_negative_rows(self):
        columns = [(v & 3) | ((v >> 2) << 52) for v in range(16)]
        for bank in combinations_with_replacement(columns, 3):
            terms = {
                reduce(and_, [bank[i] for i in range(3) if mask >> i & 1])
                for mask in range(1, 8)
            }
            unions = {u | v for u in terms for v in terms}

            def dominates(u, v):
                return (v & 3 & ~u) == 0 and ((u & ~v) >> 52) == 0

            maxima = {v for v in unions if not any(u != v and dominates(u, v) for u in unions)}
            for split in (2, 3):
                prefix, path = bank[:split], bank[split:]
                positive_terms = set()
                for wire in prefix:
                    positive_terms = add_generator(positive_terms, wire)
                _, children = direct_children(path, base=prefix, terms=positive_terms, pivots=[], cap=18)
                expected = {tuple(sorted((*path, w))) for w in maxima}
                self.assertEqual(set(children), expected, (bank, split))


if __name__ == "__main__":
    unittest.main()
