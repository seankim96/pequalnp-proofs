"""Check fixed original-bank packings directly after adding two OR grant columns."""
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache, partial
from hashlib import sha256
from itertools import combinations, combinations_with_replacement

from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_packing import exact_residual_covers, transpose
from order3_case35_grant_search import maximal
from order3_case35_pivot_packings import verify_certificate


def positive_pairs(word):
    """Encode the pairs of accepted positives without enumerating negative pivots."""
    remaining = word & ((1 << 52) - 1)
    out = 0
    while remaining:
        low = remaining & -remaining
        remaining ^= low
        out |= remaining << (52 * (low.bit_length() - 1))
    return out


def compile_certificates(bank, certs):
    positives = [transpose(bank, i) for i in range(52)]

    @lru_cache(None)
    def base_failures(row):
        failures = 0
        for word in bank:
            if not (word >> row) & 1:
                failures |= positive_pairs(word)
        return failures

    for cert in certs.values():
        verify_certificate(bank, cert, 18)
        singles = tuple((52 + r, sum(1 << i for i in flags)) for r, flags in cert["single"])
        assert len(singles) in (1, 2)
        pivots = [transpose(bank, r) for r, _ in singles]
        edges = []
        for a, b in combinations(sorted(cert["joint"]), 2):
            common = positives[a] & positives[b]
            mask = sum(1 << i for i, pivot in enumerate(pivots) if common & ~pivot == 0)
            assert mask
            edges.append((a * 52 + b, mask))
        joint = positive_pairs(sum(1 << i for i in cert["joint"]))
        independent = [(row, positive_pairs(pack), base_failures(row)) for row, pack in singles]
        yield singles, edges, joint, independent


def check_seconds(bank, first, compiled, donor_index):
    _, terms = canonical_terms((*bank, first))
    words = maximal({a | b for a, b in combinations_with_replacement(terms, 2)})
    full = (1 << len(words)) - 1

    @lru_cache(None)
    def column(row):
        return sum(1 << j for j, word in enumerate(words) if (word >> row) & 1)

    @lru_cache(None)
    def eligible_single(row, pack):
        # A new common bit between two packed positives must be present at the pivot.
        if not (first >> row) & 1 and (first & pack).bit_count() >= 2:
            return 0
        return column(row) | sum(1 << j for j, word in enumerate(words)
                                 if (word & pack).bit_count() < 2)

    cohit = [0] * (52 * 52)
    first_hits = [False] * len(cohit)
    for a, b in combinations(range(52), 2):
        idx = a * 52 + b
        cohit[idx] = column(a) & column(b)
        first_hits[idx] = bool(first & (1 << a) and first & (1 << b))
    covered = 0
    first_pairs = positive_pairs(first)
    second_pairs = [positive_pairs(word) for word in words]
    for singles, edges, joint, independent in compiled:
        candidates = full & ~covered
        for row, pack in singles:
            candidates &= eligible_single(row, pack)
        if not candidates:
            continue
        first_mask = sum(((first >> row) & 1) << i for i, (row, _) in enumerate(singles))
        cols = [column(row) for row, _ in singles]
        missing = [full, full ^ cols[0]]
        if len(cols) == 2:
            missing.extend([full ^ cols[1], full ^ (cols[0] | cols[1])])
        for pair, mask in edges:
            if first_hits[pair]:
                mask &= first_mask
                if not mask:
                    candidates = 0
                    break
            candidates &= ~(cohit[pair] & missing[mask])
            if not candidates:
                break
        # Independently validate each new witness in the opposite orientation.
        # At a pivot, union the positive pairs hit by every wire dark at that pivot.
        # A joint pair must escape this failure set for at least one pivot.
        newly = candidates
        while newly:
            low = newly & -newly
            newly ^= low
            idx = low.bit_length() - 1
            bad_at_every_pivot = joint
            for row, packed, failures in independent:
                if not (first >> row) & 1:
                    failures |= first_pairs
                if not (words[idx] >> row) & 1:
                    failures |= second_pairs[idx]
                assert not (packed & failures)
                bad_at_every_pivot &= failures
            assert not bad_at_every_pivot
        covered |= candidates
        if covered == full:
            break
    width = (len(words) + 7) // 8
    missed = [r for r in range(len(words)) if not (covered >> r) & 1]
    residual = exact_residual_covers((*bank, first), terms, words, missed)["records"]
    exchanges = {str(r): donor_index[words[r]] for r, _, value in residual
                 if (value is None or value <= 18) and words[r] in donor_index}
    return dict(total=len(words), packed=covered.bit_count(),
                packed_sha256=sha256(covered.to_bytes(width, "little")).hexdigest(),
                residual=residual, exchange=exchanges)


def replay(bank, first, ranks, certs):
    compiled = list(compile_certificates(bank, certs))
    # A swapped first grant must be constructible on the original bank.
    _, terms = canonical_terms(bank)
    constructible = {a | b for a, b in combinations_with_replacement(terms, 2)}
    assert all(w in constructible for w in first)
    donor_index = {w: i for i, w in enumerate(first)}
    assert len(donor_index) == len(first)
    job = partial(_range, bank, compiled, donor_index)
    batches = [[(r, first[r]) for r in ranks[i::4]] for i in range(4)]
    with ProcessPoolExecutor(4) as pool:
        return {str(r): record for batch in pool.map(job, batches) for r, record in batch}


def _range(bank, compiled, donor_index, batch):
    return [(r, check_seconds(bank, w, compiled, donor_index)) for r, w in batch]


def exchange_rounds(records, already_excluded, discharged=()):
    """A donor inside the incoming frontier must be closed in a strictly earlier round."""
    pending = set(map(int, records)) - set(already_excluded)
    discharged = set(discharged)
    rounds = []
    while pending:
        closed = []
        for rank in sorted(pending):
            item = records[str(rank)]
            missed = [str(r) for r, _, cost in item["residual"]
                      if (cost is None or cost <= 18) and (rank, r) not in discharged]
            if all(r in item["exchange"] and item["exchange"][r] not in pending for r in missed):
                closed.append(rank)
        if not closed:
            break
        rounds.append(closed)
        pending.difference_update(closed)
    return rounds, sorted(pending)


def projected_jobs(records, pending, discharged=()):
    """Group reciprocal pairs only when the two complete grant words swap places."""
    pending = set(pending)
    discharged = set(discharged)
    jobs = {}
    for rank in sorted(pending):
        item = records[str(rank)]
        for second, _, cost in item["residual"]:
            if (rank, second) in discharged or (cost is not None and cost > 18):
                continue
            donor = item["exchange"].get(str(second))
            if donor is not None and donor not in pending:
                continue
            key = ("pair", min(rank, donor), max(rank, donor)) if donor is not None else (
                "ordered", rank, second)
            jobs.setdefault(key, []).append([rank, second])
    return list(jobs.values())


@lru_cache(4)
def second_bank(bank):
    _, terms = canonical_terms(bank)
    return maximal({a | b for a, b in combinations_with_replacement(terms, 2)})


def check_projection(bank, first, members, seconds, raw_seconds):
    from order3_case35_grant1584_exchange import projected
    from order3_case35_grant1599_completion import raw_replay
    rank, index = members[0]
    base = (*bank, first[rank])
    words = second_bank(base)
    for other, second in members[1:]:
        assert first[other] == words[index]
        assert second_bank((*bank, first[other]))[second] == first[rank]
    result = projected((index, words[index]), base, seconds, 48, 4, True)
    raw = None
    if result["verdict"] == "EXCLUDED":
        raw = raw_replay(result, bank=base, choices=words, seconds=raw_seconds)
        assert raw == "UNKNOWN" or raw == result["primary"] == result["replay"]
    return dict(members=members, result=result, raw=raw, seconds=seconds, raw_seconds=raw_seconds)


def confirmed(record):
    rec = record["result"]
    return (rec["verdict"] == "EXCLUDED" and rec["primary"] == rec["replay"] == record["raw"]
            and rec["primary"][-1] == 0 and rec["maximum"] > 4)


def audit_bulk(profile, bank, first, before, completed, certs, recompute, raw_replay):
    records = profile["records"]
    assert sorted(map(int, records)) == before and completed in before
    if recompute:
        assert replay(bank, first, before, certs) == records
    rounds, pending = exchange_rounds(records, [completed])
    assert rounds == profile["exchange_rounds"] and pending == profile["remaining"]
    groups = projected_jobs(records, pending)
    log = profile["projections"]
    assert [v["members"] for v in log] == groups
    checked = [v for v in log if confirmed(v)]
    if recompute and raw_replay:
        from order3_case35_grant1584_exchange import limit_memory
        # Keep discovery limits in the ledger. Allow the full audit a larger replay budget.
        with ProcessPoolExecutor(4, initializer=limit_memory) as pool:
            futures = [(v, pool.submit(check_projection, bank, first, v["members"],
                                       max(20, v["seconds"]), max(120, v["raw_seconds"]))) for v in checked]
            for record, future in futures:
                rebuilt = future.result()
                if rebuilt["result"]["verdict"] == "UNKNOWN" or rebuilt["raw"] == "UNKNOWN":
                    raise RuntimeError(f"UNKNOWN on replay of {record['members']}")
                assert confirmed(rebuilt) and rebuilt["result"] == record["result"]
    discharged = {tuple(pair) for v in checked for pair in v["members"]}
    rounds, pending = exchange_rounds(records, [completed], discharged)
    assert rounds == profile["final_rounds"]
    assert projected_jobs(records, pending, discharged) == profile["unfinished"]
    return pending
