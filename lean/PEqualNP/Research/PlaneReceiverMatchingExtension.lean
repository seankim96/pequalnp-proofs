import Mathlib.Logic.Function.Basic

/-- An unsaturable color-to-neighbor matching lets every residual list coloring extend. -/
theorem PEqualNP.Research.PlaneReceiverMatchingExtension :
∀ {V C : Type} (edge : V → V → Prop) (allow : V → C → Prop)
    (v : V) (f : V → C),
    ¬ edge v v →
    (∀ x, x ≠ v → allow x (f x)) →
    (∀ x y, x ≠ v → y ≠ v → edge x y → f x ≠ f y) →
    (¬ ∃ pick : {c // allow v c} → V, Function.Injective pick ∧
      ∀ c, (edge v (pick c) ∨ edge (pick c) v) ∧ allow (pick c) c.val) →
    ∃ g : V → C, (∀ x, x ≠ v → g x = f x) ∧
      (∀ x, allow x (g x)) ∧ ∀ x y, edge x y → g x ≠ g y
    := by
  classical
  intro V C edge allow v f loop lists proper noMatch
  have free : ∃ c : {c // allow v c}, ∀ y, (edge v y ∨ edge y v) → f y ≠ c.val := by
    by_contra h
    have blocked (c : {c // allow v c}) :
        ∃ y, (edge v y ∨ edge y v) ∧ f y = c.val := by
      by_contra missing
      exact h ⟨c, fun y hy he => missing ⟨y, hy, he⟩⟩
    let pick := fun c => Classical.choose (blocked c)
    have adj (c : {c // allow v c}) : edge v (pick c) ∨ edge (pick c) v := (Classical.choose_spec (blocked c)).1
    have same (c : {c // allow v c}) : f (pick c) = c.val :=
      (Classical.choose_spec (blocked c)).2
    apply noMatch
    refine ⟨pick, ?_, ?_⟩
    · intro a b e
      exact Subtype.ext ((same a).symm.trans ((congrArg f e).trans (same b)))
    · intro c
      have hv : pick c ≠ v := by
        intro e
        rcases adj c with a | a <;> exact loop (e ▸ a)
      exact ⟨adj c, same c ▸ lists _ hv⟩
  obtain ⟨c, unused⟩ := free
  let g := fun x => if x = v then c.val else f x
  refine ⟨g, fun x h => by simp [g, h], ?_, ?_⟩
  · intro x
    by_cases h : x = v
    · subst x
      simpa [g] using c.property
    · simpa [g, h] using lists x h
  · intro x y h
    by_cases hx : x = v
    · subst x
      have hy : y ≠ v := fun e => loop (e ▸ h)
      simpa [g, hy] using (unused y (Or.inl h)).symm
    · by_cases hy : y = v
      · subst y
        simpa [g, hx] using unused x (Or.inr h)
      · simpa [g, hx, hy] using proper x y hx hy h
