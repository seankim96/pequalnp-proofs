import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra

namespace PEqualNP.Research

/-- For nested candidate reads, one read covers all signed targets if each pair admits
a common read. Repeated targets include singleton tests. The least index covering all
positive requirements is a uniform witness, even for an infinite target family. -/
theorem PlaneNestedReadPairCriterion :
    ∀ (R I : Type) (pos : R → Prop) (t : I → R → Prop) (wire : Nat → R → Prop) (k : Nat),
    (∀ a b, a ≤ b → b ≤ k → ∀ r, wire a r → wire b r) →
    ((∃ a, a ≤ k ∧ ∀ i r, (pos r → t i r → wire a r) ∧ (¬ pos r → wire a r → t i r)) ↔
     ∀ i j : I, ∃ b, b ≤ k ∧ ∀ u : I, u = i ∨ u = j →
       ∀ r, (pos r → t u r → wire b r) ∧ (¬ pos r → wire b r → t u r)) := by
  classical
  intro R I pos t wire k nested
  constructor
  · rintro ⟨a, ha, cover⟩ i j
    exact ⟨a, ha, fun u _ => cover u⟩
  · intro pair
    let enough := fun a => ∀ i r, pos r → t i r → wire a r
    have top : enough k := by
      intro i r hp ht
      obtain ⟨b, hb, h⟩ := pair i i
      exact nested b k hb (Nat.le_refl k) r ((h i (Or.inl rfl) r).1 hp ht)
    have existsEnough : ∃ a, enough a := ⟨k, top⟩
    let a := Nat.find existsEnough
    have ha : a ≤ k := Nat.find_min' existsEnough top
    have good : enough a := Nat.find_spec existsEnough
    refine ⟨a, ha, fun i r => ⟨good i r, ?_⟩⟩
    intro hn hwire
    by_cases zero : a = 0
    · obtain ⟨b, hb, h⟩ := pair i i
      exact (h i (Or.inl rfl) r).2 hn (nested a b (by omega) hb r hwire)
    · have fails : ¬ enough (a - 1) := Nat.find_min existsEnough (by change a - 1 < a; omega)
      change ¬ ∀ j s, pos s → t j s → wire (a - 1) s at fails
      push_neg at fails
      obtain ⟨j, s, hs, hj, missing⟩ := fails
      obtain ⟨b, hb, h⟩ := pair i j
      have ab : a ≤ b := by
        by_contra! small
        exact missing (nested b (a - 1) (by omega) (by omega) s ((h j (Or.inr rfl) s).1 hs hj))
      exact (h i (Or.inl rfl) r).2 hn (nested a b ab hb r hwire)

end PEqualNP.Research
