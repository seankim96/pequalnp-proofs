"""Check residual completion against all raw pairs of nonempty conjunctions."""
from functools import reduce
from itertools import combinations, combinations_with_replacement
from operator import and_
import unittest

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_shared_or_repair import ALL, complete_operand, factors, meet


class ResidualCompletionTest(unittest.TestCase):
    def test_no_free_empty_conjunction(self):
        cols = [p | (n << 52) for p in range(4) for n in range(4)]
        for a,b in combinations_with_replacement(cols,2):
            original = (a,)
            bank = (*original,b)
            raw = {reduce(and_,fs) for k in (1,2) for fs in combinations(bank,k)}
            words = [x|y for x,y in combinations_with_replacement(raw,2)]
            lefts=canonical_terms(bank)[1]
            def core(on):
                fs=factors(original,on)
                return bool(fs),meet(original,fs) if fs else ALL
            for on in range(4):
                for n in range(4):
                    off=n<<52
                    pair=complete_operand(lefts,bank,core,on,off)
                    expected=any(not on & ~w and not w & off for w in words)
                    self.assertEqual(pair is not None,expected)
                    if pair is not None:
                        (left,right)=pair
                        g=meet(bank,left)|meet(bank,right)
                        self.assertFalse(on & ~g or g & off)
