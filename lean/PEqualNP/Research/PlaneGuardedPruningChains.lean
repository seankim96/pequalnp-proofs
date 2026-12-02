import Mathlib.Logic.Relation
import Mathlib.Data.Bool.Basic

namespace PEqualNP.Research

private def mask : (Nat → Bool) → Bool → (Nat → Bool) → Nat → Bool := fun guard useGuard col i => col i && (!useGuard || guard i)

private def dominates : (Nat → Bool) → (Nat → Bool) → (Nat → Bool) → Prop := fun positive x y => ∀ i, if positive i then y i ≤ x i else x i ≤ y i

private def step : (Nat → Bool) → (Nat → Bool) → List (Nat → Bool) → List (Nat → Bool) → Prop := fun positive guard src dst => ∀ a ∈ src, ∃ b ∈ dst, ∃ m : Bool,
    dominates positive (mask guard m b) a

private theorem composeMask (positive guard a b c : Nat → Bool) (u v : Bool)
    (ab : dominates positive (mask guard u b) a)
    (bc : dominates positive (mask guard v c) b) :
    dominates positive (mask guard (u || v) c) a := by
  intro i
  have h := ab i
  have k := bc i
  cases hp : positive i <;> cases hg : guard i <;> cases u <;> cases v <;>
    simp_all [mask] <;> first | exact le_trans h k | exact le_trans k h

private theorem collapse (positive guard : Nat → Bool) {src dst : List (Nat → Bool)}
    (chain : Relation.ReflTransGen (step positive guard) src dst) :
    step positive guard src dst := by
  induction chain with
  | refl =>
    intro a ha
    exact ⟨a, ha, false, fun i => by cases positive i <;> simp [mask]⟩
  | tail _ link ih =>
    intro a ha
    obtain ⟨b, hb, u, ab⟩ := ih a ha
    obtain ⟨c, hc, v, bc⟩ := link b hb
    exact ⟨c, hc, u || v, composeMask positive guard a b c u v ab bc⟩

theorem PlaneGuardedPruningChains :
    ∀ (positive guard : Nat → Bool) (src dst : List (Nat → Bool)),
    Relation.ReflTransGen (step positive guard) src dst →
    ∀ a ∈ src, ∃ b ∈ dst, ∃ m : Bool, ∀ existing : Bool,
      dominates positive (mask guard (m || existing) b) (mask guard existing a) := by
  intro positive guard src dst chain a ha
  obtain ⟨b, hb, m, ab⟩ := collapse positive guard chain a ha
  refine ⟨b, hb, m, ?_⟩
  intro existing i
  have h := ab i
  cases hp : positive i <;> cases hg : guard i <;> cases m <;> cases existing <;>
    simp_all [mask, Bool.le_iff_imp]

end PEqualNP.Research
