import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum

/-- Minimum palette extension for two fixed fiber partitions of a Boolean receiver.
    On cross-fiber edges, a differing mate already separates the two operands. -/
theorem PEqualNP.Research.PlaneReceiverPaletteDeficiency :
∀ {A B : Type} {q d : Nat} (left : A → Fin q) (right : B → Fin q)
    (edge : A → B → Prop) (mateL : A → Bool) (mateR : B → Bool)
    (compatible : Fin q → Finset (Fin q)),
    (∀ i j, j ∈ compatible i ↔
      ∀ a b, left a = i → right b = j → edge a b → mateL a ≠ mateR b) →
    ((∃ relabel : Fin q → Fin q ⊕ Fin d, Function.Injective relabel ∧
      ∀ a b, edge a b → mateL a = mateR b →
        relabel (left a) ≠ Sum.inl (right b)) ↔
    ∀ s : Finset (Fin q), s.card ≤ (s.biUnion compatible).card + d)
    := by
  classical
  intro A B q d left right edge mateL mateR compatible h
  let choices := fun i => (compatible i).disjSum (Finset.univ : Finset (Fin d))
  have cardChoices (s : Finset (Fin q)) (hs : s.Nonempty) :
      (s.biUnion choices).card = (s.biUnion compatible).card + d := by
    have sets : s.biUnion choices =
        (s.biUnion compatible).disjSum (Finset.univ : Finset (Fin d)) := by
      ext k
      cases k with
      | inl j => simp [choices]
      | inr k => simpa [choices] using (show ∃ a, a ∈ s from hs)
    rw [sets, Finset.card_disjSum]
    simp
  have hall := Finset.all_card_le_biUnion_card_iff_existsInjective' choices
  constructor
  · rintro ⟨f, inj, proper⟩ s
    by_cases hs : s.Nonempty
    · rw [← cardChoices s hs]
      apply hall.mpr ⟨f, inj, ?_⟩ s
      intro i
      cases e : f i with
      | inr k => simp [choices]
      | inl j =>
        apply Finset.inl_mem_disjSum.mpr
        apply (h i j).mpr
        intro a b ha hb hab same
        exact proper a b hab same (by rw [ha, hb, e])
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  · intro bound
    obtain ⟨f, inj, permitted⟩ := hall.mp (by
      intro s
      by_cases hs : s.Nonempty
      · simpa only [cardChoices s hs] using bound s
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs])
    refine ⟨f, inj, ?_⟩
    intro a b hab same collision
    have mem := permitted (left a)
    rw [collision] at mem
    exact (h _ _ |>.mp (Finset.inl_mem_disjSum.mp mem)) a b rfl rfl hab same
