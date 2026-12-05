"""Replay the 18 positive words, negative pivot and matching restricted depth bound."""
from pathlib import Path
from order3_case35_first10_certify import audit_root, children, parent_pool, transpose

FLAGS = (49, 46, 43, 37, 35, 31, 27, 20, 30, 18, 16, 15, 14, 17, 28, 11, 5, 3)
PIVOT = 48

def replay():
    audit_root(171, 14)
    bank = tuple(parent_pool())
    bank += (bank[36] | bank[37],)
    bank += (bank[8] | bank[42],)
    assert children(bank)[3222] == bank[11] | bank[18]
    bank += (bank[11] | bank[18],)
    words = [transpose(bank, flag) for flag in FLAGS]
    pivot = transpose(bank, 52 + PIVOT)
    statement = Path(__file__).with_name("statements") / "PlaneCase35Rank3222OrDepth.txt"
    lines = statement.read_text().splitlines()
    assert "#[" + ", ".join(map(str, words)) + "]" in lines[0]
    assert lines[1].strip() == f"let neg : BitVec 46 := {pivot}"
    for k in range(len(bank)):
        if not (pivot >> k & 1):
            assert sum(word >> k & 1 for word in words) <= 1
    # Each positive supplies its own literal false at the pivot. Pairing the
    # literals in rounds realizes the matching bound on these 19 rows.
    level = []
    for word in words:
        diff = word & ~pivot
        assert diff
        level.append(bank[(diff & -diff).bit_length() - 1])
    depth = 0
    while len(level) > 1:
        level = [level[i] | level[i + 1] if i + 1 < len(level) else level[i]
                 for i in range(0, len(level), 2)]
        depth += 1
    assert depth == 5 and all(level[0] >> f & 1 for f in FLAGS)
    assert not (level[0] >> (52 + PIVOT) & 1)
    print("18 positive rows, negative pivot 48, matching restricted OR depth 5")

if __name__ == "__main__":
    replay()
