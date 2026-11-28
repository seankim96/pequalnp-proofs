import Mathlib.Data.Fintype.Sum

/-- On a base clique, index the four Boolean operand cells by their diagonal
    (operand XOR) and side (first operand). Opposite cells may share colors. -/
theorem PEqualNP.Research.PlaneReceiverCliquePalette :
∀ (n : Bool → Bool → Nat) (k : Nat),
    (∃ color : (d s : Bool) → Fin (n d s) → Fin k,
      (∀ d s, Function.Injective (color d s)) ∧
      ∀ s t x y, color false s x ≠ color true t y) ↔
    max (n false false) (n false true) + max (n true false) (n true true) ≤ k
    := by
  intro n k
  let width := fun d => max (n d false) (n d true)
  have fits (d s) : n d s ≤ width d := by
    cases s
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  constructor
  · rintro ⟨c, injective, separate⟩
    have bound (s t : Bool) : n false s + n true t ≤ k := by
      let f : Fin (n false s) ⊕ Fin (n true t) → Fin k := Sum.elim (c false s) (c true t)
      have inj : Function.Injective f := by
        intro x y h
        cases x with
        | inl x =>
          cases y with
          | inl y => exact congrArg Sum.inl (injective _ _ h)
          | inr y => exact False.elim (separate _ _ _ _ h)
        | inr x =>
          cases y with
          | inl y => exact False.elim (separate _ _ _ _ h.symm)
          | inr y => exact congrArg Sum.inr (injective _ _ h)
      simpa using Fintype.card_le_of_injective f inj
    have h₁ := bound false false
    have h₂ := bound false true
    have h₃ := bound true false
    have h₄ := bound true true
    omega
  · intro hk
    change width false + width true ≤ k at hk
    let c (d s : Bool) (x : Fin (n d s)) : Fin k :=
      match d with
      | false => ⟨x.val, by have := fits false s; omega⟩
      | true => ⟨width false + x.val, by have := fits true s; omega⟩
    refine ⟨c, ?_, ?_⟩
    · intro d s x y h
      have eq := congrArg Fin.val h
      apply Fin.ext
      cases d <;> simpa [c] using eq
    · intro s t x y h
      have eq := congrArg Fin.val h
      simp [c] at eq
      have := fits false s
      omega
