"""Replay negative clique certificates, with negative row IDs indexed from zero."""
from order3_case35_grant1584_packing import transpose
from order3_prefix_search import test_rows


def verify(bank, ids):
    assert ids == sorted(set(ids)) and all(0 <= i < 468 for i in ids)
    selected = sum(1 << i for i in ids)
    positive = [transpose(bank, p) for p in range(52)]
    for i in ids:
        row = transpose(bank, 52 + i)
        covered = 1 << i
        for p in positive:
            # A partner must supply every true coordinate of p missing from row i.
            missing = p & ~row
            partners = selected
            while missing and partners:
                bit = missing & -missing
                partners &= bank[bit.bit_length() - 1] >> 52
                missing ^= bit
            covered |= partners
            if covered == selected:
                break
        assert covered == selected, f"negative {i} has an uncertified partner"


def audit(bank, grants, remaining_before, first, certificates):
    raw = bank[:26]
    assert [transpose(raw, i) for i in range(520)] == [row for row, _ in test_rows()]
    assert len(grants) > max(remaining_before)
    verify(raw, list(range(468)))
    shared, single = certificates
    for record, expected_ranks in [(shared, remaining_before), (single, [first])]:
        assert record["ranks"] == expected_ranks
        for rank in expected_ranks:
            verify((*bank, grants[rank]), record["negatives"])
