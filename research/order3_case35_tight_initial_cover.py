"""Test consecutive ORs after a fixed raw third OR using exact pivot-false wire covers."""
import argparse
import gzip
import json
from pathlib import Path
from collections import Counter

from order3_case35_cover_sat import check
from order3_case35_first_or import packing as verify
from order3_case35_h19_masked_point_pairs import guard_unions, prefix_sources
from order3_case35_h19_zero_twelve_certificates import POS, packing
from order3_case35_initial_cover import cover_solver


def replay_next(pool, rows, cap):
    """Rebuild the set-cover problem with all prior ORs already in the wire bank."""
    guard = pool[32]
    wires = pool + [v & guard for v in pool]
    candidates = set(guard_unions(pool))
    for row in rows:
        solve = cover_solver(wires, row)
        if solve(POS) > cap:
            candidates = {w for w in candidates if not (w >> (52 + row)) & 1
                          and solve(POS & ~w) < cap}
        solve.cache_clear()
        if not candidates:
            break
    return candidates


def audit(i, j, solver, archive, fifth):
    bank = prefix_sources()
    bank.append(bank[i] | bank[j])
    guard = bank[32]
    bank_masks = [wire & guard for wire in bank]
    choices = set(guard_unions(bank))
    floors = Counter()
    failures = {}
    hard_rows = []
    triples_rows = []
    pack_pass = set(choices)
    cover_pass = set(choices)
    for row in range(468):
        def false(w):
            return not (w >> (52 + row)) & 1
        supports = {wire & POS for wire in bank if false(wire)}
        flags = packing(tuple(sorted(w for w in supports if w.bit_count() > 1)))
        _, mask = verify(bank + bank_masks, (row, flags))
        solve = cover_solver(bank + bank_masks, row)
        floor = solve(POS)
        floors[floor] += 1
        if floor > 15:
            triples_rows.append((floor, row))
        if floor > 16:
            hard_rows.append((floor, row))
        if floor < len(flags):
            raise ValueError("cover smaller than packing")
        if len(flags) == 18:
            pack_pass = {w for w in pack_pass if false(w) and (w & mask).bit_count() >= 2}
        if floor > 17:
            # A feasible size-17 cover must use the fresh wire. Its guard
            # mask is dominated by the wire or by the guard on this row.
            failed = {w for w in cover_pass if not false(w) or solve(POS & ~w) > 16}
            failures.update((w, row) for w in failed)
            cover_pass -= failed
        solve.cache_clear()
    if not cover_pass <= pack_pass:
        raise ValueError("exact cover did not dominate packing")
    print("minimum initial cover sizes", sorted(floors.items()))
    print("fourth OR columns / packing survivors / exact-cover survivors",
          len(choices), len(pack_pass), len(cover_pass))
    extra = sorted(pack_pass - cover_pass)
    verdicts = Counter()
    widths = Counter()
    certificates = []
    for w in extra:
        row = failures[w]
        pool = bank + bank_masks + [w, w & guard]
        verdict = check(solver, pool, row, 17)
        verdicts[verdict] += 1
        if verdict == "SAT":
            raise ValueError("exact cover and SAT replay disagree")
        supports = {v & POS for v in pool if not (v >> (52 + row)) & 1}
        flags = packing(tuple(sorted(s for s in supports if s.bit_count() > 1)))
        verify(pool, (row, flags))
        widths[len(flags)] += 1
        certificates.append(dict(column=hex(w), pivot=row, flags=list(flags), cover_sat=verdict))
    print("extra exclusions / first failing rows", sorted(Counter(failures[w] for w in extra).items()))
    print("post-fourth packing widths / SAT verdicts at cover limit 17",
          sorted(widths.items()), sorted(verdicts.items()))
    if fifth:
        pairs = {y: set(guard_unions(bank + [y])) for y in cover_pass}
        initial = sum(map(len, pairs.values()))
        for floor, row in sorted(hard_rows, reverse=True):
            solve = cover_solver(bank + bank_masks, row)
            for y, candidates in pairs.items():
                ym = 0 if y >> (52 + row) & 1 else y & POS
                if solve(POS & ~ym) <= 15:
                    continue
                # Every cover of size 16 must now use z. The remaining
                # fifteen slots can use y once, unless y is true at the pivot.
                pairs[y] = {z for z in candidates if not (z >> (52 + row)) & 1
                            and (solve(POS & ~z) <= 15 or solve(POS & ~(z | ym)) <= 14)}
            solve.cache_clear()
        print("fourth/fifth truth-column pairs / cover survivors / fourths with a surviving fifth",
              initial, sum(map(len, pairs.values())), sum(bool(v) for v in pairs.values()))
        triples = {(y, z): set(guard_unions(bank + [y, z]))
                   for y, zs in pairs.items() for z in zs}
        initial_triples = sum(map(len, triples.values()))
        for _, row in sorted(triples_rows, reverse=True):
            solve = cover_solver(bank + bank_masks, row)
            for (y, z), candidates in triples.items():
                if not candidates:
                    continue
                # Consider all subsets of the first two optional new wires.
                available = [v & POS for v in (y, z) if not (v >> (52 + row)) & 1]
                subsets = [(0, 0)]
                for support in available:
                    subsets += [(mask | support, used + 1) for mask, used in subsets]
                if any(solve(POS & ~mask) + used <= 15 for mask, used in subsets):
                    continue
                triples[y, z] = {q for q in candidates if not (q >> (52 + row)) & 1 and
                                 any(solve(POS & ~(q | mask)) + used <= 14 for mask, used in subsets)}
            solve.cache_clear()
        print("fourth/fifth/sixth OR triples / cover survivors",
              initial_triples, sum(map(len, triples.values())))
        # Directly rebuild the full pool per prefix as a cross-check on
        # eliminating optional wires by subset expansion. Rows whose original
        # cover is already within budget can only improve as wires are added.
        pair_rows = [row for _, row in sorted(hard_rows, reverse=True)]
        triple_rows = [row for _, row in sorted(triples_rows, reverse=True)]
        for y, kept in pairs.items():
            if replay_next(bank + [y], pair_rows, 16) != kept:
                raise ValueError("full-bank replay disagrees on a fifth OR")
        for (y, z), kept in triples.items():
            if replay_next(bank + [y, z], triple_rows, 15) != kept:
                raise ValueError("full-bank replay disagrees on a sixth OR")
        print("full-bank replays matched for fourth prefixes / fifth prefixes", len(pairs), len(triples))
    if archive is not None:
        data = dict(third_or=[i, j], extra_exclusions=certificates,
                    surviving_columns=list(map(hex, sorted(cover_pass))))
        if fifth:
            data["surviving_pairs"] = [[hex(y), hex(z)] for y in sorted(pairs) for z in sorted(pairs[y])]
            data["surviving_triples"] = [[hex(y), hex(z), hex(q)] for y, z in sorted(triples)
                                         for q in sorted(triples[y, z])]
        archive.write_bytes(gzip.compress(json.dumps(data, separators=(",", ":")).encode(), mtime=0))
    if extra:
        print("first excluded truth column / pivot", hex(extra[0]), failures[extra[0]])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("i", type=int, choices=range(45))
    cli.add_argument("j", type=int, choices=range(45))
    cli.add_argument("solver")
    cli.add_argument("--archive", type=Path, help="save the new packing certificates and surviving truth columns")
    cli.add_argument("--fifth", action="store_true", help="extend every surviving fourth OR through two further ordinary ORs")
    args = cli.parse_args()
    audit(args.i, args.j, args.solver, args.archive, args.fifth)
