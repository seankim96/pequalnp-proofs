"""Guard against circular grant exchanges and against counting timed-out raw replays."""
import unittest

from order3_case35_two_grant_packing import confirmed, exchange_rounds, projected_jobs


class GrantExchangeTest(unittest.TestCase):
    def test_reciprocal_exchange_needs_an_independent_exclusion(self):
        records = {
            "3": {"residual": [[7, [], None]], "exchange": {"7": 8}},
            "8": {"residual": [[2, [], 18]], "exchange": {"2": 3}},
        }
        rounds, pending = exchange_rounds(records, [])
        self.assertEqual((rounds, pending), ([], [3, 8]))
        self.assertEqual(projected_jobs(records, pending), [[[3, 7], [8, 2]]])
        self.assertEqual(exchange_rounds(records, [], [(3, 7)]), ([[3], [8]], []))

    def test_raw_timeout_keeps_a_factored_exclusion_open(self):
        factored = dict(verdict="EXCLUDED", primary=[3, 0], replay=[3, 0], maximum=18)
        self.assertFalse(confirmed(dict(result=factored, raw="UNKNOWN")))
        self.assertTrue(confirmed(dict(result=factored, raw=[3, 0])))
