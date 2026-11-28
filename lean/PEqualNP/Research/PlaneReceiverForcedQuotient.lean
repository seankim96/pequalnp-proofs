import Mathlib.Data.Fintype.Sum

/-- Rows seeing the same k-clique must share the one remaining color. Contracting
all such fibers preserves colorability, including edges between different fibers. -/
theorem PEqualNP.Research.PlaneReceiverForcedQuotient :
∀ {V Q : Type} {k : Nat} (edge : V → V → Prop) (rep : V → Q) (sectionRow : Q → V),
    (∀ q, rep (sectionRow q) = q) →
    (∀ x y, rep x = rep y → x ≠ y →
      ∃ c : Fin k → V, (∀ i j, i ≠ j → edge (c i) (c j)) ∧
        ∀ i, edge (c i) x ∧ edge (c i) y) →
    ((∃ f : V → Fin (k+1), ∀ x y, edge x y → f x ≠ f y) ↔
      ∃ g : Q → Fin (k+1), ∀ x y, edge x y → g (rep x) ≠ g (rep y))
    := by
  classical
  intro V Q k edge rep sectionRow section_ok fibers
  constructor
  · rintro ⟨f, proper⟩
    have constant (x y : V) (eq : rep x = rep y) : f x = f y := by
      by_contra clash
      obtain ⟨c, clique, hit⟩ := fibers x y eq (fun h => clash (congrArg f h))
      let paint : Fin k ⊕ Bool → Fin (k+1) := Sum.elim (fun i => f (c i))
        (fun b => if b then f y else f x)
      have inj : Function.Injective paint := by
        intro a b same
        cases a with
        | inl i =>
          cases b with
          | inl j =>
            by_cases h : i = j
            · exact congrArg Sum.inl h
            · exact False.elim (proper _ _ (clique i j h) same)
          | inr t =>
            cases t
            · exact False.elim (proper _ _ (hit i).1 same)
            · exact False.elim (proper _ _ (hit i).2 same)
        | inr t =>
          cases b with
          | inl i =>
            cases t
            · exact False.elim (proper _ _ (hit i).1 same.symm)
            · exact False.elim (proper _ _ (hit i).2 same.symm)
          | inr u =>
            cases t <;> cases u
            · rfl
            · exact False.elim (clash same)
            · exact False.elim (clash same.symm)
            · rfl
      have bound := Fintype.card_le_of_injective _ inj
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at bound
      omega
    refine ⟨fun q => f (sectionRow q), ?_⟩
    intro x y e
    simpa only [constant (sectionRow (rep x)) x (section_ok _),
      constant (sectionRow (rep y)) y (section_ok _)] using proper x y e
  · rintro ⟨g, proper⟩
    exact ⟨fun x => g (rep x), proper⟩
