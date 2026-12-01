import Batteries.Data.List.Basic

namespace PEqualNP.Research

private def charges (b : Nat) (ds : List Nat) : Nat :=
  (ds.filter (fun d => decide (b < d))).length

private def baseline (b : Nat) (cs : List Nat) : Nat :=
  (cs.map (fun c => min c b)).sum

private def excess (q : Nat) (cs : List Nat) : Nat :=
  (cs.map (fun c => c - q)).sum

private theorem dual (b t : Nat) {ds cs : List Nat}
    (h : List.Forall₂ (· ≤ ·) ds cs) :
    ds.sum ≤ baseline b cs + t * charges b ds + excess (b+t) cs := by
  induction h with
  | nil => simp [baseline, charges, excess]
  | @cons d c ds cs dc _ ih =>
    by_cases hd : b < d
    · simp [baseline, charges, excess, hd, Nat.mul_succ] at ih ⊢
      omega
    · simp [baseline, charges, excess, hd] at ih ⊢
      omega

private theorem upperPart (b t : Nat) (xs : List Nat) (h : ∀ c ∈ xs, b+t ≤ c) :
    baseline b xs + t * xs.length + excess (b+t) xs = xs.sum := by
  induction xs with
  | nil => simp [baseline, excess]
  | cons c cs ih =>
    have hc := h c (by simp)
    have restBound := ih (fun v hv => h v (by simp [hv]))
    simp [baseline, excess, Nat.mul_succ] at restBound ⊢
    omega

private theorem lowerPart (q : Nat) (xs : List Nat) (h : ∀ c ∈ xs, c ≤ q) :
    excess q xs = 0 := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have restBound := ih (fun v hv => h v (by simp [hv]))
    simp [excess, Nat.sub_eq_zero_of_le hc] at restBound ⊢
    exact restBound

private theorem witness (b : Nat) (hi lo : List Nat) :
    List.Forall₂ (· ≤ ·) (hi ++ lo.map (fun c => min c b)) (hi ++ lo) ∧
    charges b (hi ++ lo.map (fun c => min c b)) ≤ hi.length := by
  have tail : List.Forall₂ (· ≤ ·) (lo.map (fun c => min c b)) lo ∧
      charges b (lo.map (fun c => min c b)) = 0 := by
    induction lo with
    | nil => exact ⟨.nil, rfl⟩
    | cons c cs ih =>
      refine ⟨.cons (Nat.min_le_left ..) ih.1, ?_⟩
      simpa [charges, Nat.not_lt.mpr (Nat.min_le_right c b)] using ih.2
  induction hi with
  | nil => simpa using And.intro tail.1 (Nat.le_of_eq tail.2)
  | cons c cs ih =>
    refine ⟨.cons (Nat.le_refl _) ih.1, ?_⟩
    have restBound := ih.2
    by_cases h : b < c <;> simp [charges, h] at restBound ⊢ <;> omega

/-- Exact capacity with a bounded number of witness rows above the per-row budget. -/
theorem PlaneCase35BudgetedRowCapacity (b t need : Nat) (hi lo : List Nat)
    (large : ∀ c ∈ hi, b + t ≤ c) (small : ∀ c ∈ lo, c ≤ b + t) :
    (∃ ds : List Nat, List.Forall₂ (· ≤ ·) ds (hi ++ lo) ∧
      (ds.filter (fun d => decide (b < d))).length ≤ hi.length ∧ need ≤ ds.sum) ↔
    need ≤ hi.sum + (lo.map (fun c => min c b)).sum := by
  constructor
  · rintro ⟨ds, fits, count, amount⟩
    have bound := dual b t fits
    have price := Nat.mul_le_mul_left t count
    change t * charges b ds ≤ _ at price
    have top := upperPart b t hi large
    have low := lowerPart (b+t) lo small
    simp [baseline, excess, List.map_append, List.sum_append] at bound top low
    omega
  · intro ok
    obtain ⟨fits, count⟩ := witness b hi lo
    exact ⟨_, fits, count, by simpa [List.sum_append] using ok⟩

end PEqualNP.Research
