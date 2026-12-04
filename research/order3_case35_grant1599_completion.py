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
import signal

from order3_case35_first_or_batch import replay, timeout_handler
from order3_case35_first_or_envelopes import canonical_terms
from order3_case35_grant1584_exchange import limit_memory, projected
from order3_case35_grant1584_packing import exact_residual_covers, transpose
from order3_case35_grant_search import maximal
from order3_case35_h19_masked_point_pairs import parent_pool

LEDGER = Path("research/results/case35-grant1599-complete-172.json.gz")
LEAN = Path("lean/PEqualNP/Research/PlaneGrant1599CommonTrue.lean")


def verify_packing(bank, choices, cert, lean=LEAN):
    source = lean.read_text()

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
    if "witnesses" in cert:
        mask = sum(1 << (52 + r) for r in rows)
        flags = (1 << 52) - 1
        matches = {}
        for rank, w in enumerate(choices):
            factors = [i for i, col in enumerate(bank) if (w & flags) & ~col == 0]
            witness = (1 << 520) - 1
            for i in factors:
                witness &= bank[i]
            if witness & mask & ~w == 0:
                assert w & flags & ~witness == 0
                matches[str(rank)] = factors
        assert cert["witnesses"] == matches
        return
    assert all(bank[13] >> (52 + r) & 1 or bank[22] >> (52 + r) & 1 for r in rows)
    hits = sum(all(w >> (52 + r) & 1 for r in rows) for w in choices)
    assert hits == cert["second_hits"]


def exact_batch(start, bank, terms, choices):
    ranks = range(start, min(start + 12, len(choices)))
    return exact_residual_covers(bank, terms, choices, ranks)["records"]


def raw_replay(record, bank, choices, seconds=45):
    rank, rows = record["rank"], record["rows"]
    mask = (1 << 52) - 1 | sum(1 << (52 + r) for r in rows)
    small = tuple(w & mask for w in (*bank, choices[rank]))
    signal.signal(signal.SIGALRM, timeout_handler)
    signal.alarm(seconds)
    try:
        return replay(small, 4, joint=True, factorize=False, ors=17, rows=rows,
                      residual_rows=False)
    except (TimeoutError, MemoryError):
        return "UNKNOWN"
    finally:
        signal.alarm(0)


def audit(recompute, checkpoint=LEDGER, run_raw=False, instance=None):
    data = json.loads(gzip.decompress(checkpoint.read_bytes()))
    prior_blob = Path(data["prior_checkpoint"]).read_bytes()
    assert sha256(prior_blob).hexdigest() == data["prior_sha256"]
    prior = json.loads(gzip.decompress(prior_blob))
    raw = gzip.decompress(Path(prior["parent_archive"]).read_bytes())
    assert sha256(raw).hexdigest() == prior["parent_inflated_sha256"] == data["parent_inflated_sha256"]
    first = [int(x, 16) for x in json.loads(raw)]
    bank = tuple(parent_pool())
    rank = data["packing"]["first"]
    factors = data.get("first_conjunctions")
    if factors is None:
        factors = [[i] for i in data.get("first_operands", [13, 22])]
    assert len(factors) == 2 and all(factors)
    operands = []
    for term in factors:
        word = (1 << 520) - 1
        for i in term:
            assert 0 <= i < len(bank)
            word &= bank[i]
        operands.append(word)
    assert first[rank] == operands[0] | operands[1]
    before = prior["remaining_indices"]
    if "two_grant_packing" in data:
        from order3_case35_two_grant_packing import audit_bulk
        still_open = audit_bulk(data["two_grant_packing"], bank, first, before, rank,
                                prior["conjunction_transfer"]["certs"], recompute, run_raw)
        assert still_open == data["remaining_indices"]
    else:
        assert rank in before and [r for r in before if r != rank] == data["remaining_indices"]
    extended = (*bank, first[rank])
    _, terms = canonical_terms(extended)
    choices = maximal({a | b for a, b in combinations_with_replacement(terms, 2)})
    assert len(choices) == data["packing"]["second_choices"]
    digest = sha256(b"".join(w.to_bytes(65, "little") for w in choices)).hexdigest()
    assert digest == data["ordered_second_words_sha256"]
    if "conjunction_transfer" in data:
        from order3_case35_conjunction_transfer import discover, replay as replay_transfer
        transfer = data["conjunction_transfer"]
        if recompute:
            assert discover(bank, data["certificate_search_node_cap"]) == (transfer["stat"], transfer["certs"])
        previous = prior["six_pivot_collision"]
        counts = replay_transfer(bank, first, before, transfer["certs"], previous["packs"])
        assert counts == transfer["counts"]
        assert all([old, total] == previous["counts"][r]
                   for r, (total, _, old, _) in counts.items())
    if "six_pivot_collision" in data:
        from order3_case35_grant_collisions import previous_overlap, replay as replay_collisions
        profile = data["six_pivot_collision"]
        assert replay_collisions(bank, first, before, profile["packs"]) == profile["counts"]
        assert previous_overlap(bank, first, before, profile["packs"], prior) == profile["previous_overlap"]
    if "two_grant_bound" in data:
        from order3_case35_two_grant_replay import covered_counts
        assert covered_counts(bank, first, before, data) == data["two_grant_bound"]["counts"]
    if "negative_cliques" in data:
        from order3_case35_negative_clique import audit as audit_cliques
        audit_cliques(bank, first, before, rank, data["negative_cliques"])
    if "triangle_optimum" in data:
        from order3_case35_triangle import audit as audit_triangle
        audit_triangle(bank, first, data)
    if "two_pivot_optimum" in data:
        from functools import reduce
        from operator import and_, or_
        from order3_case35_initial_cover import FLAGS
        witness = data["two_pivot_optimum"]
        rows = witness["negative_rows"]
        witness_terms = witness["terms"]
        assert sorted(map(len, witness_terms)) == [1] * 18 + [2]
        assert all(0 <= j < len(extended) for term in witness_terms for j in term)
        word = reduce(or_, (reduce(and_, (extended[j] for j in term)) for term in witness_terms))
        assert word & FLAGS == FLAGS
        assert [n for n in range(468) if not (word >> (52+n)) & 1] == rows
        positives = [transpose(extended, i) for i in range(52)]
        negatives = [transpose(extended, 52+n) for n in rows]
        assert positives[witness["or_only_obstruction"]] & ~reduce(or_, negatives) == 0
        stmt = Path(f"research/statements/PlaneGrant{rank}TwoPivotOptimum.txt").read_text()
        assert stmt.startswith(f"let pos : List Nat := {positives}\n  let neg : List Nat := {negatives}\n")
        transfer = witness.get("transfer")
        if transfer:
            from itertools import combinations
            pack = transfer["packing_at_46"]
            assert rows == [46, 379] and len(set(pack)) == len(pack) == 19
            assert all(0 <= i < 52 for i in pack)
            # The upper-bound circuit uses only the original prefix bank.
            assert all(j < len(bank) for term in witness_terms for j in term)
            covered = []
            for r in data["remaining_indices"]:
                bank_r = (*bank, first[r])
                ps = [transpose(bank_r, i) for i in pack]
                a, b = (transpose(bank_r, 52+n) for n in rows)
                if all((x & y & ~a) == 0 for x, y in combinations(ps, 2)):
                    if transpose(bank_r, witness["or_only_obstruction"]) & ~(a | b) == 0:
                        covered.append(r)
            assert covered == transfer["covered_remaining_ranks"]
    if "prefix_color_refinement" in data:
        # Vertex types distinguish wires, positive tests and negative tests.
        neighbors = [[43 + i for i in range(520) if w >> i & 1] for w in bank]
        neighbors.extend([j for j, w in enumerate(bank) if w >> i & 1] for i in range(520))
        colors = [0] * 43 + [1] * 52 + [2] * 468
        rounds = []
        while len(set(colors)) < len(colors):
            keys = [(c, tuple(sorted(colors[j] for j in adj))) for c, adj in zip(colors, neighbors, strict=True)]
            palette = {v: i for i, v in enumerate(sorted(set(keys)))}
            assert len(palette) > len(set(colors))
            colors = [palette[key] for key in keys]
            rounds.append([len(set(part)) for part in (colors[:43], colors[43:95], colors[95:])])
        assert rounds == data["prefix_color_refinement"]
    if "dnf_projection" in data:
        from order3_case35_grant1871_projection import verify_projection
        verify_projection(extended, data["dnf_projection"], recompute)
    if "single_pivot_optima" in data:
        from order3_case35_initial_cover import FLAGS, cover_solver
        positives = [transpose(extended, i) for i in range(52)]
        certificates = data["single_pivot_optima"]
        assert len(certificates) == 468
        for n, (ids, status, pack) in enumerate(certificates):
            pivot = transpose(extended, 52+n)
            assert ids and len(ids) == len(set(ids))
            assert all(0 <= i < len(extended) and not (pivot >> i & 1) for i in ids)
            assert all(any(p >> i & 1 for i in ids) for p in positives)
            assert status == "FOUND" and len(set(pack)) == len(pack) == len(ids)
            assert all(0 <= i < 52 for i in pack)
            assert all(not (positives[i] & positives[j] & ~pivot) for i, j in combinations(pack, 2))
            if recompute:
                assert len(ids) == cover_solver(extended, n)(FLAGS)
        if rank == 1867:
            fixture = Path("research/PlaneGrant1867SinglePivotExact.lean").read_text()
            ids, _, pack = certificates[46]
            literals = [json.loads(line) for line in re.findall(
                r"private def (?:positives|packed) : List Nat := (\[[^\n]+\])", fixture)]
            assert literals == [positives, [positives[i] for i in pack]]
            assert f"private def pivot : Nat := {transpose(extended, 52 + 46)}\n" in fixture
            gates = [(int(a), int(b)) for a, b in re.findall(r"⟨\.or, \[(\d+), (\d+)\]⟩", fixture)]
            assert gates == [(ids[0] if k == 0 else len(extended) + k - 1, w)
                             for k, w in enumerate(ids[1:])]
            assert len(gates) == 17
    if "first_joint_pair_probe" in data:
        from order3_case35_joint_pivots import direct_cover
        probe = data["first_joint_pair_probe"]
        rows = probe["rows"]
        assert rows == [i for i, (ids, _, _) in enumerate(data["single_pivot_optima"]) if len(ids) == 18]
        classes = probe["color_classes"]
        assert sorted(i for c in classes for i in c) == rows
        assert [(a, b) for a, b, _ in probe["joint_minima"]] == list(combinations(rows, 2))
        assert probe["edge_threshold"] == 20 and len(classes) == 11
        for a, b, value in probe["joint_minima"]:
            if recompute:
                assert direct_cover(extended, (a, b))(FLAGS) == value
            assert value < 20 or all(a not in c or b not in c for c in classes)
    if "auxiliary_packings" in data:
        packs = {int(row): points for row, points in data["auxiliary_packings"].items()}
        flags = [transpose(extended, i) for i in range(52)]
        for row, points in packs.items():
            mask = transpose(extended, 52 + row)
            assert 0 <= row < 468 and len(set(points)) == len(points) == 19
            assert all(0 <= i < 52 for i in points)
            assert all(not (flags[i] & flags[j] & ~mask) for i, j in combinations(points, 2))
        groups = {"true": [], "sparse": [], "miss": []}
        for r, word in enumerate(choices):
            # Directly test that no pair acquires a shared bit absent on the pivot.
            common = any((word >> (52 + n)) & 1 for n in packs)
            compatible = any(all(not ((word >> i) & (word >> j) & 1)
                                 for i, j in combinations(points, 2)) for points in packs.values())
            groups["true" if common else "sparse" if compatible else "miss"].append(r)
        assert data["auxiliary_groups"] == groups
        if rank == 1862:
            fixture = Path("research/PlaneGrant1862AuxiliaryExample.lean").read_text()
            literals = [json.loads(xs) for xs in re.findall(r"\| (?:false|true) => (\[[^\n]+\])", fixture)]
            assert literals == [[flags[i] for i in packs[n]] for n in (48, 377)]
            pivots = [int(n) for n in re.findall(r"\| (?:false|true) => (\d+)", fixture)]
            assert pivots == [transpose(extended, 52+n) for n in (48, 377)]
            assert choices[771] == extended[30] | extended[42]
            assert 771 in groups["sparse"]

    if "pivot_packings" in data:
        from order3_case35_pivot_packings import lean_instance, packings, verify_certificate
        certs = data["pivot_packings"]
        assert set(map(int, certs)) == {r for r, _, minimum in data["residual_records"]
                                       if minimum is not None and minimum > 18}
        for r, cert in certs.items():
            verify_certificate((*extended, choices[int(r)]), cert, 18)
        if "shared_packings" in data:
            from order3_case35_pivot_packings import shared_packings
            groups = data["shared_packings"]
            assert sorted(r for ranks in groups.values() for r in ranks) == sorted(map(int, certs))
            for source, ranks in groups.items():
                for r in ranks:
                    verify_certificate((*extended, choices[r]), certs[source], 18)
            if recompute:
                assert shared_packings(extended, choices, certs) == groups
        if "two_grant_spectrum" in data:
            from order3_case35_two_grant_spectrum import cooperation
            assert cooperation(bank, first[rank], choices, replay=recompute) == data["two_grant_spectrum"]
        if "singleton_spectrum" in data:
            from order3_case35_singleton_spectrum import compact_exclusions, spectrum
            assert spectrum(extended, choices, replay=recompute) == data["singleton_spectrum"]
            compact = data["compact_projection"]
            assert compact_exclusions(extended, choices, compact["rows"]) == compact["verdicts"]
            assert compact["verdicts"]["remaining"] == sorted(map(int, data["exchange_donors"]))
        if "auxiliary_packing_profile" in data:
            from order3_case35_auxiliary_profile import verify_auxiliary_profile
            verify_auxiliary_profile(extended, choices, data, recompute)
        if "two_pivot_screen" in data:
            from order3_case35_singleton_spectrum import compact_exclusions
            from collections import Counter
            screen = data["two_pivot_screen"]
            rows = screen["rows"]
            assert compact_exclusions(extended, choices, rows) == screen["verdicts"]
            if recompute:
                from order3_case35_initial_cover import FLAGS, cover_solver
                histogram = Counter()
                for word in choices:
                    costs = [cover_solver((*extended, word), n)(FLAGS) for n in rows]
                    histogram[",".join(map(str, costs))] += 1
                assert histogram == screen["term_histogram"]
        if "signed_envelopes" in data:
            from order3_case35_initial_cover import FLAGS
            envelopes = data["signed_envelopes"]
            assert set(envelopes) == set(data["shared_packings"])
            for source, bins in envelopes.items():
                assert sorted(r for _, ranks in bins for r in ranks) == data["shared_packings"][source]
                for encoded, ranks in bins:
                    assert ranks
                    union, intersection = 0, (1 << 520) - 1
                    for r in ranks:
                        union |= choices[r]
                        intersection &= choices[r]
                    envelope = (union & FLAGS) | (intersection & ~FLAGS)
                    assert envelope == int(encoded, 16)
                    verify_certificate((*extended, envelope), certs[source], 18)
            size, source, index = max((len(ranks), source, i) for source, bins in envelopes.items()
                                      for i, (_, ranks) in enumerate(bins))
            expected_size = data.get("largest_envelope_size")
            if expected_size is None:
                expected_size = {1870: 865, 1878: 941, 1887: 942}[rank]
            assert size == expected_size
            envelope = int(envelopes[source][index][0], 16)
            bank45 = (*extended, envelope)
            positives = [transpose(bank45, row) for row in range(52)]
            pivots = [transpose(bank45, 52 + row) for row, _ in certs[source]["single"]]
            statement = Path(f"research/statements/PlaneGrant{rank}EnvelopeBound.txt").read_text()
            assert statement.startswith(f"let ps : List Nat := {positives}\n  let ns : List Nat := {pivots}\n")
            if "projection_witness" in data:
                witness = data["projection_witness"]
                wires = witness["inputs"]
                assert len(wires) == 19 and len(set(wires)) == 19
                output = 0
                for i in wires:
                    assert 0 <= i < len(extended)
                    output |= extended[i]
                assert output & FLAGS == FLAGS
                rejected = [n for n in range(468) if not (output >> (52 + n)) & 1]
                assert rejected == witness["rejected_negative_rows"]
                assert set(r for r, _ in certs[source]["single"]).issubset(rejected)
                # The 45th input is an arbitrary auxiliary bit. Gates begin after it.
                source_text = Path(f"lean/PEqualNP/Research/PlaneGrant{rank}EnvelopeBound.lean").read_text()
                gate_list = source_text.split("private def witness :", 1)[1].split("private theorem", 1)[0]
                actual = re.findall(r"⟨\.or, \[(\d+), (\d+)\]⟩", gate_list)
                expected = [(str(wires[0] if j == 0 else 44+j), str(w)) for j, w in enumerate(wires[1:])]
                assert actual == expected and "], 62⟩" in gate_list
        if "all_true_pivot_groups" in data:
            from order3_case35_initial_cover import FLAGS
            counted = set()
            for source, (rows, ranks) in data["all_true_pivot_groups"].items():
                cert = certs[source]
                assert rows == sorted(n for n, _ in cert["single"])
                mask = sum(1 << (52 + n) for n in rows)
                verify_certificate((*extended, FLAGS | mask), cert, 18)
                assert set(ranks).isdisjoint(counted)
                assert ranks == [i for i, w in enumerate(choices) if i not in counted and w & mask == mask]
                counted.update(ranks)
        if rank == 1869:
            fixture = Path("research/PlaneGrant1869Second458.lean").read_text()
            assert fixture == lean_instance((*extended, choices[458]), certs["458"])
        if instance is not None:
            print(lean_instance((*extended, choices[instance]), certs[str(instance)]), end="")
            return
        if recompute:
            found = packings(extended, choices, data["residual_records"],
                             node_limit=data["certificate_search_node_cap"])
            assert json.loads(json.dumps(found)) == certs
    elif "conjunction_envelope" in data:
        proof = LEAN.with_name("PlaneGrant1796ConjunctionEnvelope.lean")
        verify_packing(extended, choices, data["conjunction_envelope"], proof)
    else:
        verify_packing(bank, choices, data["common_true"])
    records = data["residual_records"]
    assert [r for r, _, _ in records] == list(range(len(choices)))
    if recompute:
        solve = partial(exact_batch, bank=extended, terms=terms, choices=choices)
        with ProcessPoolExecutor(4) as pool:
            for batch in pool.map(solve, range(0, len(choices), 12)):
                assert all(row == records[row[0]] for row in batch)
    remaining = {r for r, _, v in records if v is None or v <= 18}
    if "one_slack_colorings" in data:
        from order3_case35_pivot_coloring import probe
        colorings = data["one_slack_colorings"]
        assert set(map(int, colorings)) == remaining
        if recompute:
            for r in sorted(remaining):
                rebuilt = probe((*extended, choices[r]), data["color_budget"], data["color_node_limit"])
                assert {"rank": r, **json.loads(json.dumps(rebuilt))} == colorings[str(r)]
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
    if run_raw:
        solve = partial(raw_replay, bank=extended, choices=choices, seconds=data.get("audit_raw_seconds", 45))
        with ProcessPoolExecutor(2, initializer=limit_memory) as pool:
            for rec, frontier in zip(logs, pool.map(solve, logs), strict=True):
                if frontier == "UNKNOWN":
                    raise RuntimeError(f"rank {rec['rank']}: UNKNOWN in raw replay")
                assert frontier == rec["primary"]
    print(f"{len(choices)-len(remaining)} residual, {len(swaps)} exchange, {len(jobs)} projected; "
          f"{len(data['remaining_indices'])} first choices remain")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recompute", action="store_true", help="rerun cover DPs and both projected traversals")
    parser.add_argument("--checkpoint", type=Path, default=LEDGER)
    parser.add_argument("--raw-replay", action="store_true", help="also repeat projections without factorization")
    parser.add_argument("--emit-instance", type=int, help="emit a concrete Lean proof for a packing rank")
    args = parser.parse_args()
    audit(args.recompute, args.checkpoint, args.raw_replay, args.emit_instance)
