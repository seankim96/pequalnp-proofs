import Mathlib.Data.Bool.Basic

/-- Signed column dominance exactly characterizes covers valid for every rowwise monotone unary continuation. -/
theorem PEqualNP.Research.PlaneThirdColumnUniversalCover :
∀ (R : Type) (target : R → Bool) (columns representatives : (R → Bool) → Prop),
    (∀ x, columns x → ∃ y, representatives y ∧
      ∀ r, x r = target r → y r = target r) ↔
    (∀ f : R → Bool → Bool,
      (∀ r, f r false = true → f r true = true) →
      (∃ x, columns x ∧ ∀ r, f r (x r) = target r) →
      ∃ y, representatives y ∧ ∀ r, f r (y r) = target r) := by
  intro R target columns representatives
  constructor
  · rintro cover f mono ⟨x, mem, hit⟩
    obtain ⟨y, chosen, better⟩ := cover x mem
    refine ⟨y, chosen, ?_⟩
    intro r
    have hx := hit r
    have h := better r
    have m := mono r
    cases ht : target r <;> cases ha : x r <;> cases hb : y r <;>
      simp_all
    cases h0 : f r false with
    | false => rfl
    | true => have contra := mono r h0; rw [hx] at contra; contradiction
  · intro complete x mem
    let f (r : R) (bit : Bool) := if x r = target r then bit else target r
    have mono (r : R) : f r false = true → f r true = true := by
      by_cases h : x r = target r <;> simp [f, h]
    have accepts (r : R) : f r (x r) = target r := by
      by_cases h : x r = target r <;> simp [f, h]
    obtain ⟨y, chosen, hit⟩ := complete f mono ⟨x, mem, accepts⟩
    exact ⟨y, chosen, fun r h => by simpa [f, h] using hit r⟩
