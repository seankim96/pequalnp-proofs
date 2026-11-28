"""Certify lower and upper refinements of the case-35 fifth-receiver palette atlas."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import gzip
import json

from order3_case35_fourth_fifth_receivers import read, replay as replay_parent
from order3_case35_residual_receiver_colors import BASE, members, remove_resolved, starting_graph
from order3_case35_receiver_color_search import solve, verify_rup
from order3_case35_receiver_fractional_colors import verify


def parent():
    graph = starting_graph(True)
    third = read("case35-h19-1-3-third-receiver-58.json.gz")["attaining"]
    fourth = read("case35-h19-1-10-receiver-bounds-59.json.gz")["fourth"]
    for left, right in [((12, 22), (10, 22)), ((4, 11), (8, 11)), third[:2], fourth[:2]]:
        i, j = left
        k, l = right
        graph = remove_resolved(graph, BASE[i] | BASE[j], BASE[k] | BASE[l])
    return graph, read("case35-h19-1-10-fifth-13-palette-59.json.gz")["rows"]


def encoding(graph, live, cliques, strengthen=False):
    """A coloring restricts to this induced graph and uses every color on each 13-clique."""
    domain = list(members(live))
    assert domain and max(domain) < len(graph)
    for clique in cliques:
        assert clique.bit_count() == 13 and clique & ~live == 0
        assert all((clique ^ (1 << v)) & ~graph[v] == 0 for v in members(clique))
    pins = list(members(cliques[0]))
    variables = {}
    clauses = []
    for v in domain:
        allowed = [pins.index(v)] if v in pins else [j for j,p in enumerate(pins) if not graph[v] >> p & 1]
        row = []
        for j in allowed:
            variables[v,j] = len(variables)+1
            row.append(variables[v,j])
        clauses.append(row)
        clauses.extend([-x,-y] for i,x in enumerate(row) for y in row[:i])
    for v in domain:
        for w in members(graph[v] & live & ((1 << v)-1)):
            for j in range(13):
                if (v,j) in variables and (w,j) in variables:
                    clauses.append([-variables[v,j], -variables[w,j]])
    for clique in cliques[1:]:
        for j in range(13):
            clauses.append([variables[v,j] for v in members(clique) if (v,j) in variables])
    if strengthen:
        # The color of v occurs somewhere on each 13-clique. Only a nonneighbor can carry it.
        for v in domain:
            supports = {c & ~graph[v] for c in cliques if not (c >> v & 1)}
            minimal = []
            for mask in sorted(supports, key=lambda m: (m.bit_count(),m)):
                if mask.bit_count() > 5 or len(minimal) == 12:
                    break
                if any(s & mask == s for s in minimal):
                    continue
                minimal.append(mask)
                for j in range(13):
                    if (v,j) in variables:
                        clauses.append([-variables[v,j]] + [
                            variables[u,j] for u in members(mask) if (u,j) in variables])
    return variables, clauses


def trim_rup(text, original):
    """Keep only additions used by the empty clause, with original clause IDs."""
    additions = {}
    for line in text.splitlines():
        parts = line.split()
        if parts[1] == b"d":
            continue
        number = int(parts[0])
        additions[number] = line
        if parts[1] == b"0":
            break
    else:
        raise ValueError("no empty clause")
    live = {}
    stack = [number]
    while stack:
        i = stack.pop()
        if i <= original or i in live:
            continue
        live[i] = additions[i]
        fields = live[i].split()
        stack.extend(map(int, fields[fields.index(b"0")+1:-1]))
    return b"\n".join(live[i] for i in sorted(live)) + b"\n"


def regenerate(solver, variables, clauses):
    import subprocess
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as directory:
        cnf = Path(directory) / "c.cnf"
        proof = Path(directory) / "proof"
        with cnf.open("w") as stream:
            print("p cnf", len(variables), len(clauses), file=stream)
            for clause in clauses:
                print(*clause, 0, file=stream)
        result = subprocess.run([solver, "-q", "--lrat", "--no-binary", str(cnf), str(proof)],
                                capture_output=True, timeout=120)
        if result.returncode != 20:
            raise ValueError("could not reproduce the refutation")
        return trim_rup(proof.read_bytes(), len(clauses))


def replay(solver):
    replay_parent()
    graph, rows = parent()
    ledger = read("case35-fifth-palette-refinements-60.json.gz")
    unresolved = {i for i, row in enumerate(rows) if len(row[3]) > 13}
    assert len(unresolved) == 94
    assert {int(k) for k in ledger} == unresolved
    outcomes = Counter()
    by_previous = Counter()
    open_indices = []
    for i in sorted(unresolved):
        a,b,clique,colors,previous = rows[i]
        residual = remove_resolved(graph, int(a,16)<<52, int(b,16)<<52)
        record = ledger[str(i)]
        delta = record.get("packing", {}).copy()
        if "colors" in record:
            delta["colors"] = record["colors"]
        lo, hi = verify(residual, [clique,colors], delta)
        lo = max(lo,13)  # previous branch replay proves this for every surviving layout
        if "rup" in record:
            cert = record["rup"]
            variables, clauses = encoding(residual, int(cert["live"],16),
                                         [int(c,16) for c in cert["cliques"]],cert.get("strengthen",False))
            body = cert["body"].encode() if "body" in cert else regenerate(solver,variables,clauses)
            if sha256(body).hexdigest() != cert["sha256"]:
                raise ValueError("refutation digest changed")
            verify_rup(clauses,body)
            lo = max(lo,14)
        if "original_rup_sha256" in record:
            from tempfile import TemporaryDirectory
            with TemporaryDirectory() as directory:
                path = Path(directory) / "original.lrat.gz"
                status, _ = solve(residual, int(clique, 16), 13, solver, 120, path)
                if status != "CHECKED_UNSAT":
                    raise ValueError("the original coloring query could not be verified")
                if sha256(gzip.decompress(path.read_bytes())).hexdigest() != record["original_rup_sha256"]:
                    raise ValueError("original refutation digest changed")
            lo = max(lo, 14)
        assert lo <= hi
        outcomes[lo,hi] += 1
        verdict = "attains" if hi==13 else "excluded" if lo>13 else "open"
        by_previous[previous,verdict] += 1
        if verdict == "open":
            open_indices.append(i)
    print("Checked bounds:", sorted(outcomes.items()))
    print("Previous solver verdict / new 13-color certificate:", sorted(by_previous.items()))
    print("Open atlas indices:", open_indices)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical", help="CaDiCaL from the pinned Lean toolchain")
    replay(parser.parse_args().solver)
