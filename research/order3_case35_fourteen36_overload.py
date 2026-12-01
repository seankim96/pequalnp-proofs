"""Compute and certify sharp overload multiplicities in the OR(14,36) row-cap relaxation."""
from collections import Counter
import gzip
import json
from pathlib import Path

from order3_case35_grouped_prefix_frontier import frontier
from order3_case35_h19_and_or_and import check_record
from order3_case35_signed_witness_table import BASE, supplies

ROOT = Path(__file__).resolve().parent
STEM = 'case35-h19-14-36-mask0-'
NAME = 'PlaneCase35Fourteen36Overload'
DIGEST = 'f1cd2b09cb8a451584237038821f7a731a62bb320d3a54db3c62f747042a3309'

CORE = '''private def high (xs : List Nat) := (xs.filter (fun v => decide (20 < v))).length

private def base (cs : List Nat) := (cs.map (fun c => min c 20)).sum

private def spill (t : Nat) (cs : List Nat) := (cs.map (fun c => c - (20+t))).sum

private def fits : List Nat → List Nat → Bool
  | [], [] => true
  | d :: ds, c :: cs => decide (d ≤ c) && fits ds cs
  | _, _ => false

private theorem dualBound (t : Nat) {ds cs : List Nat} (h : fits ds cs = true) :
    ds.sum ≤ base cs + t * high ds + spill t cs := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [fits, base, high, spill]
  | cons c cs ih =>
    cases ds with
    | nil => simp [fits] at h
    | cons d ds =>
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
      have step := ih h.2
      have hdc := h.1
      by_cases hd : 20 < d
      · simp [base, high, spill, hd, Nat.mul_succ] at step ⊢
        omega
      · simp [base, high, spill, hd] at step ⊢
        omega

private theorem fitsOfZip {ds cs : List Nat} (hlen : ds.length = cs.length)
    (h : (ds.zip cs).all (fun p => decide (p.1 ≤ p.2)) = true) : fits ds cs = true := by
  induction ds generalizing cs with
  | nil => cases cs <;> simp_all [fits]
  | cons d ds ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp at hlen
      simp at h
      simpa [fits, h.1] using ih hlen (by simpa using h.2)

'''


def profile(certificate, k, need):
    # Each of the two eight-bit traces adds at most eight units to a row.
    caps = tuple(sorted((len(flags) + 16 for _, flags in certificate['packs']), reverse=True))
    baseline = sum(min(c, 20) for c in caps)
    if len(caps) != k or not baseline < need <= sum(caps):
        raise ValueError('inconsistent row-cap relaxation')
    total = baseline
    for r, c in enumerate(caps, start=1):
        t = max(c - 20, 0)
        total += t
        if total >= need:
            assert baseline + t*(r-1) + sum(max(0, v-20-t) for v in caps) < need
            return caps, need, t, r
    raise AssertionError('no feasible allocation')


def emit(profiles):
    def entry(row):
        caps, need, t, r = row
        seq = 'expand [' + ', '.join(f'({n}, {c})' for c,n in Counter(caps).items()) + ']'
        return f'({seq}, {need}, {t}, {r})'

    typ = 'List (List Nat × Nat × Nat × Nat)'
    table = '[\n  ' + ',\n  '.join(map(entry, sorted(profiles))) + ']'
    prop = '''∀ row ∈ profiles,
    (∀ ds : List Nat, ds.length = row.1.length →
      (ds.zip row.1).all (fun p => decide (p.1 ≤ p.2)) = true →
      row.2.1 ≤ ds.sum →
      row.2.2.2 ≤ (ds.filter (fun v => decide (20 < v))).length) ∧
    ∃ ds : List Nat, ds.length = row.1.length ∧
      (ds.zip row.1).all (fun p => decide (p.1 ≤ p.2)) = true ∧
      ds.sum = row.2.1 ∧ (ds.filter (fun v => decide (20 < v))).length = row.2.2.2'''
    proof = '''  have margins : ∀ row ∈ profiles,
      base row.1 + row.2.2.1 * (row.2.2.2 - 1) + spill row.2.2.1 row.1 < row.2.1 := by decide
  let allocation := fun (row : List Nat × Nat × Nat × Nat) =>
    let first := row.1.take (row.2.2.2 - 1)
    let rest := (row.1.drop row.2.2.2).map (fun v => min v 20)
    first ++ [row.2.1 - first.sum - rest.sum] ++ rest
  have witnesses : ∀ row ∈ profiles,
      let ds := allocation row
      ds.length = row.1.length ∧
      (ds.zip row.1).all (fun p => decide (p.1 ≤ p.2)) = true ∧
      ds.sum = row.2.1 ∧ high ds = row.2.2.2 := by decide
  intro row hr
  refine ⟨?_, allocation row, witnesses row hr⟩
  intro ds hlen hfit hsum
  change row.2.2.2 ≤ high ds
  apply Classical.byContradiction
  intro h
  have few : high ds ≤ row.2.2.2 - 1 := by omega
  have price := Nat.mul_le_mul_left row.2.2.1 few
  have exactBound := dualBound row.2.2.1 (fitsOfZip hlen hfit)
  have strict := margins row hr
  omega'''
    source = 'import Init\n\nnamespace PEqualNP.Research\n\n' + CORE
    expand = 'fun pairs => pairs.flatMap (fun p => List.replicate p.1 p.2)'
    expand_type = 'List (Nat × Nat) → List Nat'
    source += f'private def expand : {expand_type} := {expand}\n\n'
    source += f'set_option maxHeartbeats 8000000 in\nprivate def profiles : {typ} := {table}\n\n'
    source += f'set_option maxRecDepth 20000 in\nset_option maxHeartbeats 8000000 in\ntheorem {NAME} :\n  {prop} := by\n{proof}\n\nend PEqualNP.Research\n'
    (ROOT.parent / 'lean/PEqualNP/Research' / (NAME + '.lean')).write_text(source)
    (ROOT / 'statements' / (NAME + '.txt')).write_text(f'let expand : {expand_type} := {expand}\nlet profiles : {typ} := {table}\n{prop}\n')


def main():
    results = ROOT / 'results'
    left,right = frontier(results / (STEM+'postmask-frontier-130.json.gz'), DIGEST)
    choices = {p: [] for p in left | right}
    profiles = set()
    for mode in ('grouped','weighted'):
        with gzip.open(results / (STEM+mode+'-131.jsonl.gz')) as stream:
            for line in stream:
                a,b,cert,extra,recorded = json.loads(line)
                x,y,floor,k,width,trace,max_width = check_record(
                    (int(a,16),int(b,16),cert,extra), with_profile=True)
                def hit(p):
                    return any(supplies(w,p,BASE[32]) for w in (x,y))
                if floor != recorded or not hit(BASE[3] & BASE[15]):
                    raise ValueError('cost or anchor mismatch')
                row = profile(cert, k, width+trace)
                profiles.add(row)
                coarse = 1 + (width+trace-20*k-1)//max(1,max_width+16-20)
                assert coarse <= row[-1]
                for p,ws in choices.items():
                    if hit(p):
                        ws.append((floor,coarse,row[-1]))
    print('independent/dependent/union/covered',len(left),len(right),len(choices),sum(map(bool,choices.values())))
    data = [list(map(max, zip(*ws))) for ws in choices.values() if ws]
    for j,label in enumerate(('floor','uniform-cap overload count','individual-cap overload count')):
        print(label, sorted(Counter(a[j] for a in data).items()))
    print('products with strict improvement',sum(b<c for _,b,c in data))
    print('distinct cap profiles',len(profiles))
    emit(profiles)


if __name__ == '__main__':
    main()
