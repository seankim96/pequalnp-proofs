"""Compare the interval test with every nonempty conjunction in a tiny bank."""
from functools import reduce
from itertools import combinations, product
from operator import and_
import unittest

from order3_case35_first_or_envelopes import dominates
from order3_case35_shared_grant_menu import Menu, required


class SharedGrantMenuTest(unittest.TestCase):
    def test_two_signed_rows(self):
        positive, negative = 1, 1 << 52
        words = [0, positive, negative, positive | negative]
        menu = Menu(words)
        for size in range(len(words) + 1):
            for bank in combinations(words, size):
                for index, wire in enumerate(words):
                    augmented = (*bank, wire)
                    terms = {reduce(and_, factors)
                             for k in range(1, len(augmented) + 1)
                             for factors in combinations(augmented, k)}
                    possible = {t for t in words if any(dominates(v, t) for v in terms)}
                    for x, y in product(words, repeat=2):
                        matches = menu.allowed(*required(bank, x)) & menu.allowed(*required(bank, y))
                        self.assertEqual(bool(matches & (1 << index)), x in possible and y in possible)
