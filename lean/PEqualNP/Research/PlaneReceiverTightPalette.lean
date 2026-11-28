import Mathlib.Data.Fintype.Card

/-- A clique whose available palette has exactly its size exhausts that palette.
    A common neighbor must take a color outside it. -/
theorem PEqualNP.Research.PlaneReceiverTightPalette :
∀ {V : Type} {n k : Nat} (edge : V → V → Prop) (row : Fin n → V)
    (allowed : V → Finset (Fin k)) (palette : Finset (Fin k)),
    (∀ i j, i ≠ j → edge (row i) (row j)) →
    (∀ i, allowed (row i) ⊆ palette) →
    ∀ color : V → Fin k, (∀ v, color v ∈ allowed v) →
      (∀ v w, edge v w → color v ≠ color w) →
      n ≤ palette.card ∧
      (palette.card = n → ∀ v, (∀ i, edge (row i) v) → color v ∉ palette)
    := by
  classical
  intro V n k edge row allowed palette clique inPalette color permitted proper
  let paint := fun i => color (row i)
  let used := Finset.univ.image paint
  have inj : Function.Injective paint := by
    intro i j same
    by_contra h
    exact proper _ _ (clique i j h) same
  have size : used.card = n := by
    simpa only [used, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  have sub : used ⊆ palette := by
    intro col h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact inPalette i (permitted _)
  constructor
  · rw [← size]
    exact Finset.card_le_card sub
  · intro tight v adjacent mem
    have eq : used = palette := Finset.eq_of_subset_of_card_le sub (by omega)
    rw [← eq] at mem
    obtain ⟨i, _, hit⟩ := Finset.mem_image.mp mem
    exact proper _ _ (adjacent i) hit
