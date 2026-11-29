import Mathlib.Logic.Equiv.Fintype

/-- A clique intersection lets two independent colorings use a common palette. -/
theorem PEqualNP.Research.PlaneReceiverCliqueSeparator :
∀ {V : Type} {k : Nat} (edge : V → V → Prop) (L R : V → Prop),
    (∀ x y, edge x y → (L x ∧ L y) ∨ (R x ∧ R y)) →
    (∀ x y, L x → R x → L y → R y → x ≠ y → edge x y) →
    ((∃ f : V → Fin k, ∀ x y, edge x y → f x ≠ f y) ↔
      (∃ l : V → Fin k, ∀ x y, L x → L y → edge x y → l x ≠ l y) ∧
      (∃ r : V → Fin k, ∀ x y, R x → R y → edge x y → r x ≠ r y))
    := by
  classical
  intro V k edge L R cover clique
  constructor
  · rintro ⟨f, proper⟩
    exact ⟨⟨f, fun x y _ _ => proper x y⟩, ⟨f, fun x y _ _ => proper x y⟩⟩
  · rintro ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
    let S := {x : V // L x ∧ R x}
    have separated (x y : S) (h : x ≠ y) : edge x.val y.val :=
      clique _ _ x.property.1 x.property.2 y.property.1 y.property.2
        (fun e => h (Subtype.ext e))
    have il : Function.Injective (fun x : S => l x.val) := by
      intro x y e
      by_contra h
      exact hl _ _ x.property.1 y.property.1 (separated x y h) e
    have ir : Function.Injective (fun x : S => r x.val) := by
      intro x y e
      by_contra h
      exact hr _ _ x.property.2 y.property.2 (separated x y h) e
    letI : Finite S := Finite.of_injective _ ir
    obtain ⟨perm, agrees⟩ := Equiv.Perm.exists_extending_pair _ _ ir il
    let f := fun x => if L x then l x else perm (r x)
    have right (x : V) (hx : R x) : f x = perm (r x) := by
      by_cases h : L x
      · simpa only [f, if_pos h] using (agrees (⟨x, h, hx⟩ : S)).symm
      · simp [f, h]
    refine ⟨f, ?_⟩
    intro x y h
    rcases cover x y h with hL | hR
    · simpa only [f, if_pos hL.1, if_pos hL.2] using hl x y hL.1 hL.2 h
    · rw [right x hR.1, right y hR.2]
      exact fun e => hr x y hR.1 hR.2 h (perm.injective e)
