import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

namespace PEqualNP.Research

private def fits : {R : Type} → (R → Prop) → (R → Prop) → (R → Prop) → Prop :=
  fun {_} pos read target => ∀ r, (pos r → target r → read r) ∧ (¬ pos r → read r → target r)

/-- A union of n independently adjustable nested reads fits all signed targets if
every distinguished target together with n further targets admits joint settings. -/
theorem PlaneNestedBankObstruction :
    ∀ (R I : Type) (n k : Nat) (pos : R → Prop) (t : I → R → Prop)
      (wire : Fin n → Nat → R → Prop),
    (∀ j a b, a ≤ b → b ≤ k → ∀ r, wire j b r → wire j a r) →
    ((∃ m : Fin n → Nat, (∀ j, m j ≤ k) ∧
        ∀ i, fits pos (fun r => ∃ j, wire j (m j) r) (t i)) ↔
     ∀ i (block : Fin n → I), ∃ m : Fin n → Nat, (∀ j, m j ≤ k) ∧
       fits pos (fun r => ∃ j, wire j (m j) r) (t i) ∧
       ∀ j, fits pos (fun r => ∃ d, wire d (m d) r) (t (block j))) := by
  classical
  intro R I n k pos t wire nested
  constructor
  · rintro ⟨m, bound, allFit⟩ i block
    exact ⟨m, bound, allFit i, fun j => allFit (block j)⟩
  · intro localFit
    let safe := fun (j : Fin n) (a : Nat) (i : I) =>
      ∀ r, ¬ pos r → wire j a r → t i r
    have top (j : Fin n) : ∀ i, safe j k i := by
      intro i r hn h
      obtain ⟨m, bound, good, _⟩ := localFit i (fun _ => i)
      exact (good r).2 hn ⟨j, nested j (m j) k (bound j) (Nat.le_refl k) r h⟩
    have existsSafe (j : Fin n) : ∃ a, ∀ i, safe j a i := ⟨k, top j⟩
    let m := fun j => Nat.find (existsSafe j)
    have ok (j) : ∀ i, safe j (m j) i := Nat.find_spec (existsSafe j)
    have bound (j) : m j ≤ k := Nat.find_min' (existsSafe j) (top j)
    refine ⟨m, bound, ?_⟩
    intro i
    have blocker (j : Fin n) : ∃ v, ∀ b, b ≤ k → safe j b v → m j ≤ b := by
      by_cases hz : m j = 0
      · exact ⟨i, fun _ _ _ => hz ▸ Nat.zero_le _⟩
      · have fail : ¬ ∀ v, safe j (m j - 1) v :=
          Nat.find_min (existsSafe j) (by change m j - 1 < m j; omega)
        push_neg at fail
        obtain ⟨v, hv⟩ := fail
        refine ⟨v, ?_⟩
        intro b hb hsafe
        by_contra! small
        apply hv
        intro r hn h
        exact hsafe r hn (nested j b (m j - 1) (by omega) (by have := bound j; omega) r h)
    choose block forces using blocker
    obtain ⟨a, ha, good, others⟩ := localFit i block
    intro r
    constructor
    · intro hp ht
      obtain ⟨j, h⟩ := (good r).1 hp ht
      have lower : m j ≤ a j := forces j (a j) (ha j)
        (fun s hn w => (others j s).2 hn ⟨j, w⟩)
      exact ⟨j, nested j (m j) (a j) lower (ha j) r h⟩
    · rintro hn ⟨j, h⟩
      exact ok j i r hn h

end PEqualNP.Research
