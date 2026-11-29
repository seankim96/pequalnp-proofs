import Mathlib.Data.Fintype.EquivFin

/-- To decide colorability in the presence of a full palette clique, it
suffices to identify the selected vertex with one compatible clique vertex.
Every original edge is retained in the image, including loops. -/
theorem PEqualNP.Research.PlaneReceiverCliqueBranchQuotient :
∀ {V : Type} [DecidableEq V] {k : Nat} (edge : V → V → Prop)
    (row : Fin k → V) (v : V),
    (∀ i j, i ≠ j → edge (row i) (row j)) →
    ((∃ f : V → Fin k, ∀ x y, edge x y → f x ≠ f y) ↔
      ∃ i : Fin k, ¬ edge v (row i) ∧ ¬ edge (row i) v ∧
        let fold := fun x : V => if x = v then row i else x
        ∃ g : V → Fin k, ∀ x y,
          (∃ a b, edge a b ∧ fold a = x ∧ fold b = y) → g x ≠ g y)
    := by
  intro V inst k edge row v clique
  constructor
  · rintro ⟨f, proper⟩
    have inj : Function.Injective (fun i => f (row i)) := by
      intro i j same
      by_contra ne
      exact proper _ _ (clique i j ne) same
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj (f v)
    change f (row i) = f v at hi
    refine ⟨i, (fun h => proper _ _ h hi.symm), (fun h => proper _ _ h hi), f, ?_⟩
    have stable (x : V) : f (if x = v then row i else x) = f x := by
      by_cases h : x = v
      · simpa only [h, if_pos] using hi
      · simp [h]
    rintro _ _ ⟨a, b, hab, rfl, rfl⟩
    simpa only [stable] using proper a b hab
  · rintro ⟨i, _, _, g, hg⟩
    refine ⟨fun x => g (if x = v then row i else x), ?_⟩
    intro x y h
    exact hg _ _ ⟨x, y, h, rfl, rfl⟩
