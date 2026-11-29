import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-- A shared bank contains each resource forced by a receiver observation. -/
theorem PEqualNP.Research.PlaneReceiverMenuSharedMasks :
∀ (R P I O M : Type) (target : R → Prop) (observe : O → P → R → Prop)
    (available menu : Finset P) (tests : Finset I) (op : I → O) (witness : I → P)
    (need : P → Finset M) (bank forced : Finset M),
    let supplies := fun (d : P) (i : I) => ∀ r,
      (target r → observe (op i) (witness i) r → observe (op i) d r) ∧
      (¬ target r → observe (op i) d r → observe (op i) (witness i) r)
    (∀ i ∈ tests, witness i ∈ available) →
    (∀ m ∈ forced, ∃ i ∈ tests, ∀ d ∈ menu, supplies d i → m ∈ need d) →
    (∀ d ∈ menu, need d ⊆ bank) →
    (∀ (o : O) (f : R → Prop → Prop),
      (∀ r a b, (a → b) → f r a → f r b) →
      (∃ x ∈ available, ∀ r, f r (observe o x r) ↔ target r) →
      ∃ y ∈ menu, ∀ r, f r (observe o y r) ↔ target r) →
    forced ⊆ bank ∧ forced.card ≤ bank.card
 := by
  classical
  intro R P I O M target observe available menu tests op witness need bank forced supplies valid required prepared keep
  have obtainDonor (i : tests) : ∃ y ∈ menu, supplies y i := by
    let v := observe (op i) (witness i)
    let f (r : R) (b : Prop) := if target r then (v r → b) else (¬v r ∧ b)
    have mono (r : R) (a b : Prop) (ab : a → b) : f r a → f r b := by
      by_cases h : target r
      · exact fun ha => by simpa [f, h] using ab ∘ (show v r → a by simpa [f, h] using ha)
      · simp only [f, ite_eq_right h]
        exact fun ⟨hn, ha⟩ => ⟨hn, ab ha⟩
    have hit (r : R) : f r (v r) ↔ target r := by
      by_cases h : target r <;> simp [f, h]
    obtain ⟨y, hy, ok⟩ := keep (op i) f mono ⟨witness i, valid i i.property, hit⟩
    refine ⟨y, hy, fun r => ⟨?_, ?_⟩⟩
    · intro h
      simpa [f, v, h] using (ok r).mpr h
    · intro hn ybit
      apply Classical.byContradiction
      intro nv
      exact hn ((ok r).mp (by simpa [f, v, hn] using And.intro nv ybit))
  have incl : forced ⊆ bank := by
    intro m hm
    obtain ⟨i, hi, allDonors⟩ := required m hm
    obtain ⟨d, hd, covers⟩ := obtainDonor ⟨i, hi⟩
    exact prepared d hd (allDonors d hd covers)
  exact ⟨incl, Finset.card_le_card incl⟩
