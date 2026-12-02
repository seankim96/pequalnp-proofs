"""Search a raw third OR with all remaining ORs forced false on two tight pivots."""
import argparse
from pathlib import Path
import subprocess
import tempfile
from time import monotonic

from order3_case35_first_or import PREFIX13, packing as verify_packing
from order3_case35_h19_masked_point_pairs import prefix_sources
from order3_case35_h19_zero_twelve_certificates import POS, packing
from order3_case35_semantic_reuse import columns
from order3_prefix_search import Encoding, evaluate, test_rows


def require_novel_ors(model, offset, row_wires, packings):
    """A tight pivot charges every OR, so each older false wire must miss a flag."""
    for pivot, flags in packings.items():
        for gate_index, gate in enumerate(model.gates, start=offset):
            for donor, pivot_value in enumerate(row_wires[pivot][:gate_index]):
                if pivot_value is True:
                    continue
                differences = []
                for flag in flags:
                    prior = row_wires[flag][donor]
                    output = row_wires[flag][gate_index]
                    if prior is False:
                        differences.append(output)
                    elif prior is not True:
                        different = model.fresh()
                        model.clause(-different, output)
                        model.clause(-different, -prior)
                        differences.append(different)
                model.clause(gate.is_and, pivot_value, *differences)


def search(i, j, solver, seconds, witness, novel=False):
    prefix = PREFIX13 + ((False, 17, 19), (False, 20, 24), (False, 39, 40),
                         (True, 7, 41), (True, 3, 15), (False, 12, 42), (False, i, j))
    rows = test_rows()
    bank = columns(prefix, rows)
    if bank[:-1] != prefix_sources():
        raise ValueError("signed physical prefix differs from the packing bank")
    pivots = {52 + 46, 52 + 198}
    packings = {}
    for row in sorted(pivots):
        masks = {w & POS for w in bank if not (w >> row) & 1}
        flags = packing(tuple(sorted(mask for mask in masks if mask.bit_count() > 1)))
        packings[row] = flags
        verify_packing(bank, (row - 52, flags))
        if len(flags) != 18:
            raise ValueError(f"row {row} has width {len(flags)}, expected eighteen")

    model = Encoding(prefix, 63)
    model.require_at_least([g.is_and for g in model.gates], len(model.gates) - 17)
    active = set(range(52)) | pivots | {52 + n for n in (8, 103, 243, 404, 421)}
    row_wires = {}
    for row in sorted(active):
        wires = model.add_row(*rows[row])
        row_wires[row] = wires
        if row in pivots:
            for gate, wire in zip(model.gates, wires[len(bank):], strict=True):
                model.clause(gate.is_and, -wire)

    if novel:
        require_novel_ors(model, len(bank), row_wires, packings)

    count = 0
    deadline = monotonic() + seconds
    with tempfile.TemporaryDirectory() as tmp:
        cnf = Path(tmp) / "pivot.cnf"
        while monotonic() < deadline:
            model.write(cnf)
            remaining = deadline - monotonic()
            if remaining <= 0:
                break
            try:
                result = subprocess.run([solver, "-q", str(cnf)], capture_output=True,
                                        text=True, timeout=remaining)
            except subprocess.TimeoutExpired:
                break
            if result.returncode == 20:
                return "UNSAT (solver)", len(active), count
            if result.returncode != 10:
                raise RuntimeError(f"unexpected solver status {result.returncode}: {result.stderr}")
            values = {int(v) for line in result.stdout.splitlines() if line.startswith("v ")
                      for v in line.split()[1:] if int(v) > 0}
            gates = model.read_model(values)
            count += 1
            bad = [r for r, (x, y) in enumerate(rows) if evaluate(gates, x) != y]
            if not bad:
                with witness.open("x") as stream:
                    for op, a, b in gates:
                        print("AND" if op else "OR", a, b, file=stream)
                return "SAT (all 520 rows replayed)", len(active), count
            if active.intersection(bad):
                raise ValueError("decoded circuit disagrees with an encoded row")
            for r in bad[:4]:
                model.add_row(*rows[r])
                active.add(r)
    return "UNKNOWN", len(active), count


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("i", type=int, choices=range(45))
    cli.add_argument("j", type=int, choices=range(45))
    cli.add_argument("--seconds", type=int, required=True)
    cli.add_argument("--solver", default="cadical")
    cli.add_argument("--witness", type=Path, required=True)
    cli.add_argument("--novel", action="store_true", help="exclude ORs covered by an older wire on either packing")
    args = cli.parse_args()
    print("OR operands / seconds / verdict / encoded rows / decoded candidates",
          args.i, args.j, args.seconds, *search(args.i, args.j, args.solver, args.seconds, args.witness, args.novel))
