import Init

namespace PEqualNP.Research

private def high (xs : List Nat) := (xs.filter (fun v => decide (20 < v))).length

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

private def expand : List (Nat × Nat) → List Nat := fun pairs => pairs.flatMap (fun p => List.replicate p.1 p.2)

set_option maxHeartbeats 8000000 in
private def profiles : List (List Nat × Nat × Nat × Nat) := [
  (expand [(12, 34), (30, 33), (46, 32), (35, 31), (22, 30), (9, 29)], 3212, 14, 10),
  (expand [(12, 34), (34, 33), (37, 32), (34, 31), (11, 30), (4, 29)], 2663, 14, 2),
  (expand [(13, 34), (41, 33), (38, 32), (19, 31), (17, 30), (7, 29), (1, 28)], 2733, 14, 1),
  (expand [(28, 34), (41, 33), (41, 32), (21, 31), (12, 30), (5, 29)], 3082, 14, 9),
  (expand [(34, 34), (35, 33), (35, 32), (15, 31), (15, 30), (8, 29)], 2949, 14, 8),
  (expand [(1, 35), (16, 34), (42, 33), (40, 32), (27, 31), (12, 30), (4, 29)], 2875, 14, 3),
  (expand [(1, 35), (20, 34), (34, 33), (36, 32), (27, 31), (13, 30), (4, 29)], 2767, 14, 5),
  (expand [(1, 35), (20, 34), (45, 33), (44, 32), (23, 31), (13, 30), (3, 29)], 3093, 14, 8),
  (expand [(1, 35), (27, 34), (43, 33), (33, 32), (26, 31), (13, 30), (6, 29), (2, 28)], 3137, 14, 9),
  (expand [(2, 35), (16, 34), (38, 33), (34, 32), (27, 31), (13, 30), (9, 29)], 2826, 14, 4),
  (expand [(2, 35), (21, 34), (39, 33), (40, 32), (22, 31), (11, 30), (5, 29), (3, 28)], 2941, 14, 6),
  (expand [(2, 35), (22, 34), (46, 33), (27, 32), (24, 31), (11, 30), (4, 29), (1, 28)], 2746, 15, 1),
  (expand [(2, 35), (22, 34), (53, 33), (30, 32), (19, 31), (14, 30), (8, 29)], 3152, 14, 14),
  (expand [(2, 35), (23, 34), (41, 33), (39, 32), (19, 31), (14, 30), (1, 29)], 2784, 15, 1),
  (expand [(2, 35), (24, 34), (44, 33), (40, 32), (20, 31), (12, 30), (9, 29)], 3144, 14, 9),
  (expand [(2, 35), (24, 34), (45, 33), (35, 32), (22, 31), (10, 30), (4, 29), (1, 28)], 2953, 14, 7),
  (expand [(2, 35), (25, 34), (45, 33), (31, 32), (17, 31), (14, 30), (3, 29)], 2797, 14, 4),
  (expand [(2, 35), (26, 34), (45, 33), (35, 32), (20, 31), (9, 30), (6, 29)], 3003, 14, 11),
  (expand [(2, 35), (26, 34), (53, 33), (25, 32), (24, 31), (14, 30), (4, 29)], 3072, 14, 8),
  (expand [(2, 35), (28, 34), (42, 33), (32, 32), (20, 31), (12, 30), (4, 29)], 2838, 14, 3),
  (expand [(2, 35), (29, 34), (43, 33), (31, 32), (21, 31), (12, 30), (5, 29)], 3004, 14, 11),
  (expand [(2, 35), (29, 34), (51, 33), (32, 32), (22, 31), (9, 30), (4, 29)], 3123, 14, 11),
  (expand [(2, 35), (31, 34), (40, 33), (30, 32), (21, 31), (10, 30), (7, 29), (1, 28)], 2976, 14, 10),
  (expand [(2, 35), (33, 34), (43, 33), (36, 32), (21, 31), (12, 30), (7, 29)], 3313, 14, 17),
  (expand [(2, 35), (33, 34), (45, 33), (29, 32), (22, 31), (13, 30), (6, 29)], 3219, 14, 16),
  (expand [(2, 35), (33, 34), (48, 33), (33, 32), (20, 31), (11, 30), (6, 29)], 3300, 14, 17),
  (expand [(2, 35), (35, 34), (41, 33), (31, 32), (22, 31), (11, 30), (5, 29)], 3108, 14, 12),
  (expand [(2, 35), (35, 34), (41, 33), (37, 32), (20, 31), (14, 30), (6, 29)], 3339, 14, 17),
  (expand [(2, 35), (37, 34), (42, 33), (42, 32), (20, 31), (9, 30), (5, 29)], 3405, 14, 19),
  (expand [(3, 35), (28, 34), (41, 33), (37, 32), (23, 31), (13, 30), (5, 29)], 3160, 14, 12),
  (expand [(3, 35), (30, 34), (45, 33), (36, 32), (22, 31), (13, 30), (6, 29)], 3336, 14, 17),
  (expand [(3, 35), (33, 34), (40, 33), (37, 32), (21, 31), (10, 30), (7, 29)], 3172, 14, 11),
  (expand [(3, 35), (34, 34), (43, 33), (35, 32), (21, 31), (11, 30), (5, 29)], 3278, 14, 17),
  (expand [(4, 35), (20, 34), (29, 33), (43, 32), (23, 31), (19, 30), (5, 29), (1, 28)], 2979, 14, 7),
  (expand [(4, 35), (24, 34), (40, 33), (33, 32), (22, 31), (8, 30), (4, 29), (1, 28)], 2763, 15, 3),
  (expand [(4, 35), (27, 34), (37, 33), (31, 32), (26, 31), (11, 30), (2, 29), (2, 28)], 2847, 15, 4),
  (expand [(4, 35), (27, 34), (48, 33), (33, 32), (16, 31), (11, 30), (4, 29), (1, 28)], 2987, 14, 8),
  (expand [(4, 35), (28, 34), (43, 33), (33, 32), (18, 31), (13, 30), (9, 29), (1, 27)], 3104, 14, 9),
  (expand [(4, 35), (30, 34), (45, 33), (37, 32), (21, 31), (13, 30), (6, 29)], 3364, 14, 18),
  (expand [(4, 35), (32, 34), (42, 33), (29, 32), (18, 31), (11, 30), (6, 29)], 2975, 14, 10),
  (expand [(4, 35), (35, 34), (44, 33), (30, 32), (19, 31), (12, 30), (5, 29)], 3137, 14, 11),
  (expand [(4, 35), (38, 34), (55, 33), (24, 32), (7, 31)], 2646, 14, 6),
  (expand [(5, 35), (30, 34), (40, 33), (31, 32), (18, 31), (14, 30), (5, 29)], 2992, 14, 10),
  (expand [(5, 35), (33, 34), (49, 33), (31, 32), (21, 31), (13, 30), (6, 29)], 3425, 14, 19),
  (expand [(5, 35), (36, 34), (42, 33), (38, 32), (20, 31), (11, 30), (4, 29)], 3387, 14, 19),
  (expand [(6, 35), (20, 34), (43, 33), (27, 32), (25, 31), (15, 30), (2, 29)], 2831, 15, 5),
  (expand [(6, 35), (23, 34), (38, 33), (24, 32), (29, 31), (19, 30), (1, 29)], 2855, 15, 4),
  (expand [(6, 35), (23, 34), (53, 33), (25, 32), (22, 31), (12, 30), (4, 29)], 3010, 14, 8),
  (expand [(6, 35), (25, 34), (44, 33), (33, 32), (23, 31), (15, 30), (2, 29)], 3093, 14, 10),
  (expand [(6, 35), (32, 34), (45, 33), (27, 32), (23, 31), (12, 30), (5, 29)], 3181, 14, 13),
  (expand [(6, 35), (37, 34), (48, 33), (35, 32), (16, 31), (7, 30), (8, 29)], 3422, 14, 20),
  (expand [(6, 35), (38, 34), (52, 33), (34, 32), (14, 31), (9, 30), (4, 29)], 3438, 14, 21)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem PlaneCase35Fourteen36Overload :
  ∀ row ∈ profiles,
    (∀ ds : List Nat, ds.length = row.1.length →
      (ds.zip row.1).all (fun p => decide (p.1 ≤ p.2)) = true →
      row.2.1 ≤ ds.sum →
      row.2.2.2 ≤ (ds.filter (fun v => decide (20 < v))).length) ∧
    ∃ ds : List Nat, ds.length = row.1.length ∧
      (ds.zip row.1).all (fun p => decide (p.1 ≤ p.2)) = true ∧
      ds.sum = row.2.1 ∧ (ds.filter (fun v => decide (20 < v))).length = row.2.2.2 := by
  have margins : ∀ row ∈ profiles,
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
  omega

end PEqualNP.Research
