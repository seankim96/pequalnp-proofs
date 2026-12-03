"""Replay two ORs after a fifth AND with optional guard masks on a fixed fourth-OR bank."""
import argparse
from collections import Counter
from itertools import combinations_with_replacement
import gzip
import json
from pathlib import Path

from order3_case35_h19_masked_point_pairs import guard_unions, prefix_sources
from order3_case35_initial_cover import FLAGS, cover_solver
from order3_case35_tight_initial_cover import replay_next


def check(i, j, four, archive):
    bank = prefix_sources()
    bank.append(bank[i] | bank[j])
    layouts = [(a, b) for a in range(len(bank)) for b in range(a, len(bank))
               if bank[a] | bank[b] == four]
    if not layouts:
        raise ValueError("fourth OR must have a raw realization")
    bank.append(four)
    guard = bank[32]
    pivot_cost = []
    for row in range(468):
        solve = cover_solver(bank + [w & guard for w in bank], row)
        pivot_cost.append((solve(FLAGS), row))
        solve.cache_clear()
    if max(pivot_cost)[0] > 17:
        raise ValueError("fourth OR already fails the initial cover bound")
    rows = [row for cost, row in sorted(pivot_cost, reverse=True) if cost > 15]
    # The inserted AND is free in the OR count. The first subsequent OR
    # leaves fifteen ORs, the second fourteen, hence cover caps 16 and 15.
    # Masking either parent of an AND has the same truth column as masking
    # its output. Include repeated inputs and all earlier wires.
    inputs = set()
    for a, b in combinations_with_replacement(range(len(bank)), 2):
        product = bank[a] & bank[b]
        inputs.add(product)
        inputs.add(product & guard)
    summary = Counter()
    remaining = []
    for v in sorted(inputs):
        pool = bank + [v]
        sixths = replay_next(pool, rows, 16)
        kept = {z: replay_next(pool + [z], rows, 15) for z in sixths}
        count = sum(map(len, kept.values()))
        summary['sixth_columns_tested'] += len(guard_unions(pool))
        summary['sixth_columns_surviving'] += len(sixths)
        summary['seventh_extensions_tested'] += sum(len(guard_unions(pool + [z])) for z in sixths)
        summary['seventh_extensions_surviving'] += count
        if count:
            remaining.extend([hex(v), hex(z), hex(q)] for z, qs in kept.items() for q in sorted(qs))
    print("fourth truth column / raw operands", hex(four), min(layouts))
    print("fifth AND distinct truth columns", len(inputs))
    print("extension counts", dict(summary))
    print("surviving fifth AND columns", len({v for v, _, _ in remaining}))
    if archive:
        data = dict(third_or=[i, j], fourth_raw_or=min(layouts), fifth_columns=len(inputs),
                    counts=dict(summary), remaining=sorted(remaining))
        archive.write_bytes(gzip.compress(json.dumps(data, separators=(",", ":")).encode(), mtime=0))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("i", type=int)
    cli.add_argument("j", type=int)
    cli.add_argument("fourth", type=lambda s: int(s, 0))
    cli.add_argument("--archive", type=Path)
    args = cli.parse_args()
    check(args.i, args.j, args.fourth, args.archive)
