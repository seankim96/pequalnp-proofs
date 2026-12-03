"""Audit first grant 1599, including the bridge from boundary words to the Lean fixture."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import gzip
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import re

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_exchange import limit_memory, projected
from order3_case35_grant1584_packing import exact_residual_covers, transpose
from order3_case35_grant_search import maximal
from order3_case35_h19_masked_point_pairs import parent_pool

LEDGER = Path("research/results/case35-grant1599-complete-172.json.gz")
LEAN = Path("lean/PEqualNP/Research/PlaneGrant1599CommonTrue.lean")


def verify_packing(bank, choices, cert):
    source = LEAN.read_text()

    def literal(name):
        match = re.search(rf"def {name} : List Nat := (\[[^\]]*\])", source)
        return json.loads(match.group(1))

    pos = [transpose(bank, r) for r in range(52)]
    assert literal("positives") == pos
    rows = cert["rows"]
    neg = [transpose(bank, 52 + r) for r in rows]
    assert literal("pivots") == neg
    for i, (indices, pivots) in enumerate(zip(cert["packs"], [[neg[0]], [neg[1]], neg], strict=True)):
        assert len(indices) == len(set(indices)) == [18, 18, 19][i]
        pack = [pos[j] for j in indices]
        assert literal(f"pack{i}") == pack
        assert all(any((x & y & ~n) == 0 for n in pivots) for x, y in combinations(pack, 2))
    assert all(bank[13] >> (52 + r) & 1 or bank[22] >> (52 + r) & 1 for r in rows)
    hits = sum(all(w >> (52 + r) & 1 for r in rows) for w in choices)
    assert hits == cert["second_hits"]


def exact_batch(start, bank, terms, choices):
    ranks = range(start, min(start + 12, len(choices)))
    return exact_residual_covers(bank, terms, choices, ranks)["records"]


def audit(recompute):
    data = json.loads(gzip.decompress(LEDGER.read_bytes()))
    prior_blob = Path(data["prior_checkpoint"]).read_bytes()
    assert sha256(prior_blob).hexdigest() == data["prior_sha256"]
    prior = json.loads(gzip.decompress(prior_blob))
    raw = gzip.decompress(Path(prior["parent_archive"]).read_bytes())
    assert sha256(raw).hexdigest() == prior["parent_inflated_sha256"] == data["parent_inflated_sha256"]
    first = [int(x, 16) for x in json.loads(raw)]
    bank = tuple(parent_pool())
    assert first[1599] == bank[13] | bank[22]
    before = prior["remaining_indices"]
    assert 1599 in before and [r for r in before if r != 1599] == data["remaining_indices"]
    extended = (*bank, first[1599])
    _, terms = canonical_terms(extended)
    choices = maximal({a | b for a, b in combinations_with_replacement(terms, 2)})
    assert len(choices) == data["packing"]["second_choices"]
    digest = sha256(b"".join(w.to_bytes(65, "little") for w in choices)).hexdigest()
    assert digest == data["ordered_second_words_sha256"]
    verify_packing(bank, choices, data["common_true"])
    records = data["residual_records"]
    assert [r for r, _, _ in records] == list(range(len(choices)))
    if recompute:
        solve = partial(exact_batch, bank=extended, terms=terms, choices=choices)
        with ProcessPoolExecutor(4) as pool:
            for batch in pool.map(solve, range(0, len(choices), 12)):
                assert all(row == records[row[0]] for row in batch)
    remaining = {r for r, _, v in records if v is None or v <= 18}
    unresolved = set(before)
    donors = {w: r for r, w in enumerate(first) if r not in unresolved}
    swaps = {r: donors[choices[r]] for r in remaining if choices[r] in donors}
    assert swaps == {int(k): v for k, v in data["exchange_donors"].items()}
    jobs = sorted(remaining - swaps.keys())
    logs = data["projected_replays"]
    assert jobs == [rec["rank"] for rec in logs]
    assert all(rec["verdict"] == "EXCLUDED" and rec["primary"] == rec["replay"]
               and rec["primary"][-1] == 0 and rec["maximum"] > 4 for rec in logs)
    if recompute:
        check = partial(projected, base=extended, seconds=20, row_limit=48, depth=4, residual=True)
        with ProcessPoolExecutor(5, initializer=limit_memory) as pool:
            for rec, expected in zip(pool.map(check, [(r, choices[r]) for r in jobs]), logs, strict=True):
                if rec["verdict"] == "UNKNOWN":
                    raise RuntimeError(f"rank {rec['rank']}: UNKNOWN ({rec['reason']})")
                assert rec == expected
    print(f"{len(choices)-len(remaining)} residual, {len(swaps)} exchange, {len(jobs)} projected; "
          f"{len(data['remaining_indices'])} first choices remain")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recompute", action="store_true", help="rerun cover DPs and both projected traversals")
    audit(parser.parse_args().recompute)
