"""Check residual-pivot factorization against unrestricted conjunction enumeration."""
from itertools import combinations_with_replacement
import unittest
from order3_case35_initial_cover import FLAGS
from order3_case35_joint_pivots import direct_cover, factorized_solver
from test_order3_case35_joint_pivots import conjunctions


class ResidualCoverTest(unittest.TestCase):
    def test_bank_splits(self):
        cols = [(v & 3) | ((v >> 2) << 52) for v in range(16)]
        for bank in combinations_with_replacement(cols, 3):
            all_terms = conjunctions(bank) | {FLAGS | (3 << 52)}
            for rows in ((), (0,), (1,), (0, 1)):
                allowed = {t & 3 for t in all_terms if all(not (t >> (52+r) & 1) for r in rows)}
                expected = [0 if not m else 1 if any(m & t == m for t in allowed)
                            else 2 if m == 3 and (1 in allowed and 2 in allowed) else float('inf')
                            for m in range(4)]
                direct = direct_cover(bank, rows)
                self.assertEqual(list(map(direct, range(4))), expected)
                for split in range(4):
                    solve = factorized_solver(bank[:split])(bank[split:], rows)
                    self.assertEqual(list(map(solve, range(4))), expected)


if __name__ == "__main__":
    unittest.main()
