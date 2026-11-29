import Mathlib.Data.Bool.Basic

/-- One joint donor must preserve the successful bits of all preloaded wires on every row.
This criterion is exact for arbitrary rowwise monotone continuations of the whole tuple. -/
theorem PEqualNP.Research.PlaneJointPreloadCover :
∀ (R W : Type) (target : R → Prop) (candidates donors : (R → W → Prop) → Prop),
    (∀ x, candidates x → ∃ y, donors y ∧ ∀ r w,
      (target r → x r w → y r w) ∧ (¬ target r → y r w → x r w)) ↔
    (∀ f : R → (W → Prop) → Prop,
      (∀ r a b, (∀ w, a w → b w) → f r a → f r b) →
      (∃ x, candidates x ∧ ∀ r, f r (x r) ↔ target r) →
      ∃ y, donors y ∧ ∀ r, f r (y r) ↔ target r) := by
  classical
  intro R W target candidates donors
  constructor
  · rintro cover f mono ⟨x, hx, correct⟩
    obtain ⟨y, hy, signed⟩ := cover x hx
    refine ⟨y, hy, fun r => ⟨?_, ?_⟩⟩
    · intro accepts
      by_contra h
      exact h ((correct r).mp (mono r _ _ (fun w => (signed r w).2 h) accepts))
    · intro h
      exact mono r _ _ (fun w => (signed r w).1 h) ((correct r).mpr h)
  · intro transfer x hx
    let f (r : R) (v : W → Prop) : Prop :=
      if target r then ∀ w, x r w → v w else ∃ w, ¬ x r w ∧ v w
    have mono (r : R) (a b : W → Prop) (le : ∀ w, a w → b w) :
        f r a → f r b := by
      by_cases h : target r
      · simpa only [f, ite_eq_left h] using
          (fun (ha : ∀ w, x r w → a w) w hw => le w (ha w hw))
      · simp only [f, ite_eq_right h]
        rintro ⟨w, hn, ha⟩
        exact ⟨w, hn, le w ha⟩
    have correct (r : R) : f r (x r) ↔ target r := by
      by_cases h : target r <;> simp [f, h]
    obtain ⟨y, hy, hit⟩ := transfer f mono ⟨x, hx, correct⟩
    refine ⟨y, hy, fun r w => ⟨?_, ?_⟩⟩
    · intro h
      have allw : ∀ k, x r k → y r k := by simpa [f, h] using (hit r).mpr h
      exact allw w
    · intro h hyw
      by_contra hn
      apply h ((hit r).mp ?_)
      simpa only [f, ite_eq_right h] using (show ∃ k, ¬ x r k ∧ y r k from ⟨w, hn, hyw⟩)
