import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-- Encode a residual graph beside a full color clique using legal literals and binary edge clauses. -/
theorem PEqualNP.Research.PlaneReceiverAnchoredClauses :
∀ (V : Type) (k : Nat) (edge : V → V → Prop) (touch : V → Fin k → Prop),
    (∃ (pin : Fin k → Fin k) (color : V → Fin k),
      Function.Injective pin ∧
      (∀ v i, touch v i → color v ≠ pin i) ∧
      ∀ v w, edge v w → color v ≠ color w) ↔
    ∃ lit : V → Fin k → Bool,
      (∀ v, ∃ i, ¬ touch v i ∧ lit v i = true) ∧
      ∀ v w i, edge v w → ¬ touch v i → ¬ touch w i →
        ¬ (lit v i = true ∧ lit w i = true)
    := by
  classical
  intro V k edge touch
  constructor
  · rintro ⟨pin, color, inj, cross, proper⟩
    refine ⟨fun v i => decide (color v = pin i), ?_, ?_⟩
    · intro v
      obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj (color v)
      exact ⟨i, fun h => cross v i h hi.symm, by simp [hi]⟩
    · intro v w i h _ _ both
      have hv : color v = pin i := of_decide_eq_true both.1
      have hw : color w = pin i := of_decide_eq_true both.2
      exact proper v w h (hv.trans hw.symm)
  · rintro ⟨lit, someColor, disjoint⟩
    let color := fun v => Classical.choose (someColor v)
    have valid (v : V) : ¬ touch v (color v) ∧ lit v (color v) = true :=
      Classical.choose_spec (someColor v)
    refine ⟨id, color, fun _ _ h => h, ?_, ?_⟩
    · intro v i ht he
      change color v = i at he
      exact (valid v).1 (he.symm ▸ ht)
    · intro v w adj same
      have h : ¬ touch w (color v) ∧ lit w (color v) = true := same.symm ▸ valid w
      exact disjoint v w _ adj (valid v).1 h.1 ⟨(valid v).2, h.2⟩
