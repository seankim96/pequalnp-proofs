import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-- Feasible nonnegative charges lower-bound the total cost of a sufficient receiver menu. -/
theorem PEqualNP.Research.PlaneReceiverMenuWeightedPacking :
∀ (R P I O : Type) (target : R → Prop) (observe : O → P → R → Prop)
    (available menu : Finset P) (tests : Finset I) (op : I → O) (witness : I → P)
    (weight : I → Nat) (cost : P → Nat) (charge : P → I → Nat),
    let supplies := fun (d : P) (i : I) => ∀ r,
      (target r → observe (op i) (witness i) r → observe (op i) d r) ∧
      (¬ target r → observe (op i) d r → observe (op i) (witness i) r)
    (∀ i ∈ tests, witness i ∈ available) →
    (∀ d ∈ menu, ∀ i ∈ tests, supplies d i → weight i ≤ charge d i) →
    (∀ d ∈ menu, (∑ i ∈ tests, charge d i) ≤ cost d) →
    (∀ (o : O) (f : R → Prop → Prop),
      (∀ r a b, (a → b) → f r a → f r b) →
      (∃ x ∈ available, ∀ r, f r (observe o x r) ↔ target r) →
      ∃ y ∈ menu, ∀ r, f r (observe o y r) ↔ target r) →
    (∑ i ∈ tests, weight i) ≤ ∑ d ∈ menu, cost d
 := by
  classical
  intro R P I O target observe available menu tests op witness weight cost charge supplies valid supplied bounded keep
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
  calc
    (∑ i ∈ tests, weight i) ≤ ∑ i ∈ tests, ∑ d ∈ menu, charge d i := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨d, hd, covers⟩ := obtainDonor ⟨i, hi⟩
      exact (supplied d hd i hi covers).trans
        (Finset.single_le_sum (f := fun x => charge x i) (fun _ _ => Nat.zero_le _) hd)
    _ = ∑ d ∈ menu, ∑ i ∈ tests, charge d i := Finset.sum_comm
    _ ≤ ∑ d ∈ menu, cost d := Finset.sum_le_sum bounded
