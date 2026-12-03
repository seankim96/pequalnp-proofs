"""Compare the joint filter with all legal one-OR circuits on five rows."""
from itertools import combinations_with_replacement
import unittest

from order3_case35_grant_replay import direct_children
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_joint_pivots import direct_cover


def conjunctions(bank):
    terms = set()
    for wire in bank:
        terms.update({wire} | {term & wire for term in terms})
    return terms


class JointPivotTest(unittest.TestCase):
    def test_final_or(self):
        # Repeat the three positive rows across the 52 flag positions.
        groups = [sum(1 << j for j in range(i, 52, 3)) for i in range(3)]
        columns = [sum(g for i, g in enumerate(groups) if v >> i & 1)
                   | ((v >> 3) << 52) for v in range(32)]
        successes = failures = 0
        for bank in combinations_with_replacement(columns, 4):
            if any(cover_solver(bank, r)(FLAGS) != 2 for r in (0, 1)):
                continue
            terms = conjunctions(bank)
            clean = [t for t in terms if t >> 52 == 0]
            self.assertEqual(direct_cover(bank, [0, 1])(FLAGS), cover_solver(clean, 0)(FLAGS))
            gates = {a | b for a, b in combinations_with_replacement(terms, 2)}
            possible = any(FLAGS in conjunctions((*bank, w)) for w in gates)
            _, children = direct_children((), base=bank, terms=terms, pivots=[0, 1], cap=1, joint=True)
            found = any(FLAGS in conjunctions((*bank, *path)) for path in children)
            self.assertEqual(found, possible, bank)
            successes += possible
            failures += not possible
        self.assertGreater(successes, 0)
        self.assertGreater(failures, 0)


if __name__ == "__main__":
    unittest.main()
