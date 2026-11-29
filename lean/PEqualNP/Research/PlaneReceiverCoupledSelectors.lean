import Mathlib.Data.Fintype.Basic

/-- Replace every receiver row by a local selector, retaining conflicts between any two decoded labels. -/
theorem PEqualNP.Research.PlaneReceiverCoupledSelectors :
∀ (D : Type) (A W : D → Type) (decode : (d : D) → W d → A d)
    (conflict : (d e : D) → A d → A e → Prop),
    (∀ d a, ∃ w, decode d w = a) →
    ((∃ lit : (d : D) → A d → Bool,
       (∀ d, ∃ a, lit d a = true) ∧
       ∀ d e a b, conflict d e a b → ¬ (lit d a = true ∧ lit e b = true)) ↔
     (∃ word : (d : D) → W d,
       ∀ d e, ¬ conflict d e (decode d (word d)) (decode e (word e)))) := by
  classical
  intro D A W decode conflict onto
  constructor
  · rintro ⟨lit, nonempty, separate⟩
    have pick (d : D) : ∃ w, lit d (decode d w) = true := by
      obtain ⟨a, on⟩ := nonempty d
      obtain ⟨w, rfl⟩ := onto d a
      exact ⟨w, on⟩
    refine ⟨fun d => Classical.choose (pick d), ?_⟩
    intro d e incompatible
    exact separate d e _ _ incompatible
      ⟨Classical.choose_spec (pick d), Classical.choose_spec (pick e)⟩
  · rintro ⟨word, safe⟩
    let chosen (d : D) := decode d (word d)
    refine ⟨fun d a => decide (a = chosen d), ?_, ?_⟩
    · intro d
      exact ⟨chosen d, by simp⟩
    · rintro d e a b incompatible ⟨ha, hb⟩
      have h₁ : a = chosen d := of_decide_eq_true ha
      have h₂ : b = chosen e := of_decide_eq_true hb
      rw [h₁, h₂] at incompatible
      exact safe d e incompatible
