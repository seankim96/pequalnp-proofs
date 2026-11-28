"""Try a narrower color alphabet for the ambiguous raw OR(3,12) layouts."""
import argparse
from collections import Counter
import csv
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from order3_case35_residual_receiver_colors import (
    ALL, PREFIX, SIZE, check, members, remove_resolved, starting_graph,
)


def verify_rup(clauses, text):
    """Check the ordered unit-propagation fragment of textual LRAT."""
    db = {i: c for i, c in enumerate(clauses, 1)}
    last = len(clauses)
    for line in text.splitlines():
        fields = line.split()
        if len(fields) >= 2 and fields[1] == b"d":
            if fields[-1] != b"0":
                raise ValueError("unterminated deletion list")
            for clause in fields[2:-1]:
                db.pop(int(clause), None)
            continue
        tokens = list(map(int, fields))
        number = tokens[0]
        end = tokens.index(0, 1)
        clause = tokens[1:end]
        hints = tokens[end+1:-1]
        if number <= last or tokens[-1] != 0 or not hints or min(hints) <= 0:
            raise ValueError("unsupported or unordered LRAT addition")
        last = number
        true = {-lit for lit in clause}
        if any(-lit in true for lit in true):
            raise ValueError("tautological target clause is unsupported")
        contradicted = False
        for idx, hint in enumerate(hints):
            reason = db[hint]
            if any(lit in true for lit in reason):
                raise ValueError("satisfied propagation hint")
            undecided = [lit for lit in reason if -lit not in true]
            if not undecided:
                if idx + 1 != len(hints):
                    raise ValueError("unused propagation hints")
                contradicted = True
                break
            if len(undecided) != 1:
                raise ValueError("hint is not unit")
            true.add(undecided[0])
        if not contradicted:
            raise ValueError("no contradiction under the negated clause")
        if not clause:
            return
        db[number] = clause
    raise ValueError("no derived empty clause")


def solve(graph, clique, count, solver, seconds, proof_path=None, replay=False):
    # Protect the witness clique while folding v onto a nonadjacent u with
    # N(v) contained in N(u) in the remaining graph. Restore in reverse.
    live = ALL
    folds = []
    while True:
        before = live
        for v in list(members(live & ~clique)):
            neighbors = live & graph[v]
            for u in members(live & ~neighbors & ~(1 << v)):
                if not neighbors & ~graph[u]:
                    live ^= 1 << v
                    folds.append((v, u))
                    break
        if live == before:
            break
    pins = list(members(clique))
    todo = sorted(members(live & ~clique), key=lambda v: -(graph[v] & clique).bit_count())
    ids = {}
    clauses = []
    for v in todo:
        choices = [c for c in range(count) if c >= len(pins) or not graph[v] >> pins[c] & 1]
        for c in choices:
            ids[v, c] = len(ids) + 1
        clauses.append([ids[v, c] for c in choices])
    for i, v in enumerate(todo):
        for u in todo[:i]:
            if graph[v] >> u & 1:
                for c in range(count):
                    if (v, c) in ids and (u, c) in ids:
                        clauses.append([-ids[v, c], -ids[u, c]])
        for c in range(len(pins) + 1, count):
            clauses.append([-ids[v, c]] + [ids[w, c-1] for w in todo[:i]])
    with TemporaryDirectory() as directory:
        path = Path(directory) / "colors.cnf"
        with path.open("w") as out:
            print("p cnf", len(ids), len(clauses), file=out)
            for clause in clauses:
                print(*clause, 0, file=out)
        if replay:
            if proof_path is None:
                raise ValueError("missing proof path")
            verify_rup(clauses, gzip.decompress(proof_path.read_bytes()))
            return "CHECKED_UNSAT", None
        proof = Path(directory) / "proof.lrat"
        cmd = [solver, "-q", str(path)]
        if proof_path is not None:
            cmd = [solver, "-q", "--lrat", "--no-binary", str(path), str(proof)]
        try:
            res = subprocess.run(cmd, capture_output=True, text=True, timeout=seconds)
        except subprocess.TimeoutExpired:
            return "UNKNOWN", None
        if res.returncode == 20:
            if proof_path is None:
                return "UNSAT", None
            body = proof.read_bytes()
            verify_rup(clauses, body)
            proof_path.write_bytes(gzip.compress(body, mtime=0))
            return "CHECKED_UNSAT", None
    if res.returncode != 10:
        raise RuntimeError(f"unexpected CaDiCaL exit {res.returncode}")
    positive = {int(lit) for line in res.stdout.splitlines() if line.startswith("v ")
                for lit in line[2:].split() if int(lit) > 0}
    color = {v: i for i, v in enumerate(pins)}
    for v in todo:
        color[v] = next(c for c in range(count) if ids.get((v, c)) in positive)
    for v, u in reversed(folds):
        color[v] = color[u]
    groups = [sum(1 << v for v in range(SIZE) if color[v] == c) for c in sorted(set(color.values()))]
    check(graph, clique, groups)
    return "SAT", groups


def job(args):
    graph, key, cl, colors, solver, seconds = args
    a, b, c, d = map(int, key.split(","))
    graph = remove_resolved(graph, PREFIX[a] | PREFIX[b], PREFIX[c] | PREFIX[d])
    mask = int(cl, 16)
    cap = 1 << ((len(colors) - 1).bit_length() - 1)
    status, groups = solve(graph, mask, cap, solver, seconds)
    return key, cap, status, None if groups is None else list(map(hex, groups))


def replay_bounds(source, directory, solver=None, seconds=25):
    data = json.loads(gzip.decompress(source.read_bytes()))
    start = starting_graph(True)
    manifest = directory / "case35-h19-3-12-color-queries-51.csv"
    with manifest.open() as stream:
        threshold_queries = {
            ",".join(r[k] for k in ("fourth_left", "fourth_right", "fifth_left", "fifth_right")):
                (int(r["color_limit"]), r["status"]) for r in csv.DictReader(stream)
        }
    expected = {key for key, (_, status) in threshold_queries.items() if status == "UNSAT"}
    bounds = Counter()
    checked = []
    for key, (cl, colors) in data.items():
        a, b, c, d = map(int, key.split(","))
        graph = remove_resolved(start, PREFIX[a] | PREFIX[b], PREFIX[c] | PREFIX[d])
        clique = int(cl, 16)
        lower, upper = check(graph, clique, [int(v, 16) for v in colors])
        lo, hi = (lower - 1).bit_length(), (upper - 1).bit_length()
        proof = directory / ("case35-h19-color-" + key.replace(",", "-") + "-51.lrat.gz")
        if key in expected:
            if hi != lo + 1:
                raise ValueError("unexpected proof for a determined width")
            if threshold_queries[key][0] != 1 << lo:
                raise ValueError("color limit differs from recorded threshold")
            status, _ = solve(graph, clique, 1 << lo, solver, seconds, proof, replay=solver is None)
            if status != "CHECKED_UNSAT":
                raise ValueError("the width proof did not replay")
            lo = hi
            checked.append(key)
        bounds[lo, hi] += 1
    if set(checked) != expected:
        raise ValueError("missing layout for a recorded color refutation")
    print("replayed color refutations", checked)
    print("minimum bit counts", sorted(bounds.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path, nargs="?")
    parser.add_argument("--replay-proofs", type=Path, help="Verify stored width refutations and exit")
    parser.add_argument("--regenerate-proofs", type=Path, help="Regenerate the recorded refutations with --solver")
    parser.add_argument("--solver")
    parser.add_argument("--seconds", type=int, default=5)
    args = parser.parse_args()
    if args.replay_proofs:
        replay_bounds(args.source, args.replay_proofs)
        raise SystemExit(0)
    if args.regenerate_proofs:
        if not args.solver:
            parser.error("--regenerate-proofs requires --solver")
        replay_bounds(args.source, args.regenerate_proofs, args.solver, args.seconds)
        raise SystemExit(0)
    if args.output is None or args.solver is None:
        parser.error("search requires an output and --solver")
    data = json.loads(gzip.decompress(args.source.read_bytes()))
    graph = starting_graph(True)
    todo = [(graph, key, cl, colors, args.solver, args.seconds) for key, (cl, colors) in data.items()
            if (int(cl, 16).bit_count()-1).bit_length() < (len(colors)-1).bit_length()]
    counts = Counter()
    with ProcessPoolExecutor(max_workers=4) as workers:
        for key, cap, status, result in workers.map(job, todo):
            print(key, cap, status, flush=True)
            counts[status] += 1
            if result is not None:
                data[key][1] = result
    args.output.write_bytes(gzip.compress(json.dumps(data, separators=(",", ":")).encode(), mtime=0))
    print(dict(counts))
