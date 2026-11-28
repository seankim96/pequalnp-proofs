import Mathlib.Data.Fintype.Card

/-- A repair among selected color classes is equivalent to recoloring their
    induced graph and checking the edges left in the frozen classes. -/
theorem PEqualNP.Research.PlaneReceiverPaletteRepair :
∀ {V C : Type} (edge : V → V → Prop) (base : V → C) (free : C → Prop),
    (∃ paint : V → C,
      (∀ v w, edge v w → paint v ≠ paint w) ∧
      (∀ v, ¬ free (base v) → paint v = base v) ∧
      (∀ v, free (base v) → free (paint v))) ↔
    (∀ v w, ¬ free (base v) → ¬ free (base w) → edge v w → base v ≠ base w) ∧
    (∃ patch : {v : V // free (base v)} → {c : C // free c},
      ∀ v w, edge v.val w.val → patch v ≠ patch w)
    := by
  classical
  intro V C edge base free
  constructor
  · rintro ⟨paint, proper, fixed, inside⟩
    constructor
    · intro v w hv hw h
      simpa only [fixed v hv, fixed w hw] using proper v w h
    · refine ⟨fun v => ⟨paint v.val, inside v.val v.property⟩, ?_⟩
      intro v w h eq
      exact proper _ _ h (congrArg Subtype.val eq)
  · rintro ⟨outside, patch, proper⟩
    let paint := fun v => if h : free (base v) then (patch ⟨v, h⟩).val else base v
    refine ⟨paint, ?_, ?_, ?_⟩
    · intro v w h eq
      by_cases hv : free (base v) <;> by_cases hw : free (base w)
      · exact proper ⟨v, hv⟩ ⟨w, hw⟩ h (Subtype.ext (by simpa [paint, hv, hw] using eq))
      · have e : (patch ⟨v, hv⟩).val = base w := by simpa [paint, hv, hw] using eq
        exact hw (e ▸ (patch ⟨v, hv⟩).property)
      · have e : base v = (patch ⟨w, hw⟩).val := by simpa [paint, hv, hw] using eq
        exact hv (e.symm ▸ (patch ⟨w, hw⟩).property)
      · exact outside v w hv hw h (by simpa [paint, hv, hw] using eq)
    · intro v h
      simp [paint, h]
    · intro v h
      simpa [paint, h] using (patch ⟨v, h⟩).property
