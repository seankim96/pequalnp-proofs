import Mathlib.Logic.Relation

/-- Recolor an independent class while retaining the labels of all other rows. -/
theorem PEqualNP.Research.PlaneIndependentColorExtension :
∀ {R C : Type} (edge : R → R → Prop) (old : R → Option C),
    (∀ a b, edge a b → old a = none → old b = none → False) →
    (∀ a b c, edge a b → old a = some c → old b = some c → False) →
    ((∃ color : R → C, (∀ a c, old a = some c → color a = c) ∧
      ∀ a b, edge a b → color a ≠ color b) ↔
     ∀ a, old a = none → ∃ c, ∀ b, old b = some c → ¬ edge a b ∧ ¬ edge b a)
    := by
  classical
  intro R C edge old independent partialProper
  constructor
  · rintro ⟨color, keeps, proper⟩ a _
    refine ⟨color a, ?_⟩
    intro b hb
    have eq := keeps b _ hb
    exact ⟨fun e => proper a b e eq.symm, fun e => proper b a e eq⟩
  · intro available
    have candidates (a : R) : ∃ c, old a = some c ∨
        (old a = none ∧ ∀ b, old b = some c → ¬ edge a b ∧ ¬ edge b a) := by
      cases h : old a with
      | some c => exact ⟨c, Or.inl rfl⟩
      | none =>
        obtain ⟨c, hc⟩ := available a h
        exact ⟨c, Or.inr ⟨rfl, hc⟩⟩
    let color := fun a => Classical.choose (candidates a)
    have keeps (a c) (h : old a = some c) : color a = c := by
      have hc := Classical.choose_spec (candidates a)
      rcases hc with eq | ⟨no,_⟩
      · exact Option.some.inj (eq.symm.trans h)
      · simp [h] at no
    have safe (a) (h : old a = none) (b) (hb : old b = some (color a)) :
        ¬ edge a b ∧ ¬ edge b a := by
      rcases Classical.choose_spec (candidates a) with eq | ⟨_, ok⟩
      · simp [h] at eq
      · exact ok b hb
    refine ⟨color, keeps, ?_⟩
    intro a b e same
    cases ha : old a with
    | none =>
      cases hb : old b with
      | none => exact independent a b e ha hb
      | some c =>
        have eq := same.trans (keeps b c hb)
        exact (safe a ha b (eq.symm ▸ hb)).1 e
    | some c =>
      cases hb : old b with
      | none =>
        have eq := same.symm.trans (keeps a c ha)
        exact (safe b hb a (eq.symm ▸ ha)).2 e
      | some d =>
        have eq := (keeps a c ha).symm.trans (same.trans (keeps b d hb))
        exact partialProper a b c e ha (eq.symm ▸ hb)
