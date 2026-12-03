"""Find and independently check instances of the variable-pivot OR bound."""
from functools import lru_cache
from itertools import combinations

from order3_case35_grant1584_packing import find_pack, transpose


def verify_certificate(bank, cert, k):
    groups = [([row], flags, k) for row, flags in cert["single"]]
    groups.append(([row for row, _ in cert["single"]], cert["joint"], k + 1))
    for rows, flags, size in groups:
        ns = [transpose(bank, 52 + row) for row in rows]
        ps = [transpose(bank, flag) for flag in flags]
        assert rows and all(0 <= r < 468 for r in rows)
        assert len(flags) == len(set(flags)) and all(0 <= f < 52 for f in flags)
        assert len(flags) == size
        assert all(any((p & q) & ~n == 0 for n in ns) for p, q in combinations(ps, 2))


def packings(bank, choices, residual, k=18, node_limit=20000):
    pos = [transpose(bank, i) for i in range(52)]
    base = {}
    for row in sorted({r for _, rows, _ in residual for r in rows}):
        neg = transpose(bank, 52 + row)
        base[row] = tuple(sum(1 << j for j, y in enumerate(pos)
                              if j != i and x & y & ~neg == 0) for i, x in enumerate(pos))

    @lru_cache(maxsize=8192)
    def pack(graph, size):
        return find_pack(graph, size, node_limit)

    result = {}
    for rank, rows, _ in residual:
        w = choices[rank]
        joined = [0] * 52
        singles = []
        for row in rows:
            graph = base[row]
            if not w >> (52 + row) & 1:
                graph = tuple(mask & ~w if w >> i & 1 else mask for i, mask in enumerate(graph))
            if all((g & ~old) == 0 for g, old in zip(graph, joined)):
                continue
            status, flags = pack(graph, k)
            if status != "FOUND":
                continue
            singles.append((row, flags))
            joined = [x | y for x, y in zip(joined, graph)]
            status, joint = pack(tuple(joined), k + 1)
            if status == "FOUND":
                cert = dict(single=singles, joint=joint)
                verify_certificate((*bank, w), cert, k)
                result[str(rank)] = cert
                break
    return result


def lean_instance(bank, cert, k=18):
    """Emit a Lean application with closed finite obligations discharged by the kernel."""
    pos = [transpose(bank, i) for i in range(52)]
    neg = [transpose(bank, 52 + r) for r, _ in cert["single"]]
    lines = ["import PEqualNP.Research.PlanePivotPackingOrBound", "",
             f"private def ps : List Nat := {pos}", f"private def ns : List Nat := {neg}",
             "example (C : PEqualNP.CircuitLowerBounds.Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)",
             f"    (hp : ∀ p ∈ ps, C.eval ((List.range {len(bank)}).map (fun j => p.testBit j)) = true)",
             f"    (hn : ∀ n ∈ ns, C.eval ((List.range {len(bank)}).map (fun j => n.testBit j)) = false) :",
             f"    {k} ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec",
             "      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by",
             f"  apply PEqualNP.Research.PlanePivotPackingOrBound {len(bank)} {k} ps ns (by decide) _ _ C mono hp hn",
             "  · intro n hm", "    simp only [ns,List.mem_cons,List.not_mem_nil,or_false] at hm",
             "    rcases hm with " + " | ".join(["rfl"] * len(neg))]
    for _, indices in cert["single"]:
        lines.append(f"    · exact ⟨{[pos[i] for i in indices]}, by decide, by decide⟩")
    lines.append(f"  · exact ⟨{[pos[i] for i in cert['joint']]}, by decide, by decide⟩")
    return "\n".join(lines) + "\n"


def shared_packings(bank, choices, certs):
    """Select reusable packing certificates and assign each covered rank a witness."""
    positive = [transpose(bank, i) for i in range(52)]
    full = (1 << len(choices)) - 1

    @lru_cache(maxsize=None)
    def column(row):
        return sum(1 << r for r, w in enumerate(choices) if w >> row & 1)

    @lru_cache(maxsize=None)
    def compatible(rows, flags):
        negative = [(transpose(bank, 52 + n), column(52 + n)) for n in rows]
        keep = full
        for a, b in combinations(flags, 2):
            common = positive[a] & positive[b]
            witnesses = [values for mask, values in negative if common & ~mask == 0]
            assert witnesses
            bad = column(a) & column(b)
            for values in witnesses:
                bad &= ~values
            keep &= ~bad
        return keep

    covers = {}
    for key, cert in sorted(certs.items(), key=lambda pair: int(pair[0])):
        rows = tuple(n for n, _ in cert["single"])
        cover = compatible(rows, tuple(cert["joint"]))
        for row, flags in cert["single"]:
            cover &= compatible((row,), tuple(flags))
        assert cover >> int(key) & 1
        covers.setdefault(cover, int(key))

    remaining = sum(1 << int(key) for key in certs)
    selected = {}
    while remaining:
        best = max(covers, key=lambda mask: (mask & remaining).bit_count())
        assert best & remaining and all(str(i) in certs for i in range(len(choices)) if best >> i & 1)
        newly = best & remaining
        selected[str(covers[best])] = [i for i in range(len(choices)) if newly >> i & 1]
        remaining &= ~best
    return selected
