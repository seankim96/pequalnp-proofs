import Mathlib.Tactic.Push

/-- Every surviving clique is contained in a single fiber of at least one operand. -/
theorem PEqualNP.Research.PlaneReceiverCliqueFiber :
∀ {V X Y : Type} (edge : V → V → Prop) (pin : V → X) (mate : V → Y) (s : V → Prop),
    (∀ a b, s a → s b → a ≠ b →
      edge a b ∧ (pin a = pin b ∨ mate a = mate b)) ↔
    (∀ a b, s a → s b → a ≠ b → edge a b) ∧
      ((∀ a b, s a → s b → pin a = pin b) ∨
       (∀ a b, s a → s b → mate a = mate b))
    := by
  classical
  intro V X Y edge pin mate s
  constructor
  · intro clique
    refine ⟨fun a b ha hb ne => (clique a b ha hb ne).1, ?_⟩
    have agree (a b) (ha : s a) (hb : s b) : pin a = pin b ∨ mate a = mate b := by
      by_cases same : a = b
      · exact Or.inl (congrArg pin same)
      · exact (clique a b ha hb same).2
    by_cases constant : ∀ a b, s a → s b → pin a = pin b
    · exact Or.inl constant
    · push_neg at constant
      obtain ⟨u, v, hu, hv, different⟩ := constant
      have eq := (agree u v hu hv).resolve_left different
      have fixed (a) (ha : s a) : mate a = mate u := by
        rcases agree a u ha hu with same | h
        · have diff : pin a ≠ pin v := fun e => different (same.symm.trans e)
          exact ((agree a v ha hv).resolve_left diff).trans eq.symm
        · exact h
      exact Or.inr (fun a b ha hb => (fixed a ha).trans (fixed b hb).symm)
  · rintro ⟨base, oneFiber⟩ a b ha hb ne
    exact ⟨base a b ha hb ne, oneFiber.imp (fun h => h a b ha hb) (fun h => h a b ha hb)⟩
