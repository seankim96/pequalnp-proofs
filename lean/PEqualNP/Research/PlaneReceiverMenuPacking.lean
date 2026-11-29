import Mathlib.Data.Finset.Card

/-- Separated tagged receiver observations lower-bound any menu preserving success after each operation. -/
theorem PEqualNP.Research.PlaneReceiverMenuPacking :
∀ (R P I O : Type) (target : R → Prop) (observe : O → P → R → Prop)
    (available menu : Finset P) (tests : Finset I) (op : I → O) (witness : I → P),
    let supplies := fun (d : P) (i : I) => ∀ r,
      (target r → observe (op i) (witness i) r → observe (op i) d r) ∧
      (¬ target r → observe (op i) d r → observe (op i) (witness i) r)
    (∀ i ∈ tests, witness i ∈ available) →
    (∀ d ∈ menu, ∀ i ∈ tests, ∀ j ∈ tests, supplies d i → supplies d j → i = j) →
    (∀ (o : O) (f : R → Prop → Prop),
      (∀ r a b, (a → b) → f r a → f r b) →
      (∃ x ∈ available, ∀ r, f r (observe o x r) ↔ target r) →
      ∃ y ∈ menu, ∀ r, f r (observe o y r) ↔ target r) →
    tests.card ≤ menu.card
 := by
  classical
  intro R P I O target observe available menu tests op witness supplies valid separated keep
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
  let donor (i : tests) : menu := ⟨(obtainDonor i).choose, (obtainDonor i).choose_spec.1⟩
  have cert (i : tests) : supplies (donor i) i := (obtainDonor i).choose_spec.2
  apply Finset.card_le_card_of_injective (f := donor)
  intro i j same
  apply Subtype.ext
  exact separated (donor i) (donor i).property i i.property j j.property (cert i)
    (by rw [same]; exact cert j)
