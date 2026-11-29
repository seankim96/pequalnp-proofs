import Mathlib.Data.Fintype.Basic

/-- Replace the literals on independent receiver rows by surjective legal-label selectors. -/
theorem PEqualNP.Research.PlaneReceiverIndependentProjection :
∀ (D C K : Type) (Word : D → Type) (legal : D → C → Prop)
    (decode : (d : D) → Word d → C)
    (conflict : D → C → K → Prop) (keep : K → Bool) (untouched : Prop),
    (∀ d w, legal d (decode d w)) →
    (∀ d c, legal d c → ∃ w, decode d w = c) →
    ((∃ lit : D → C → Bool, untouched ∧
      (∀ d, ∃ c, legal d c ∧ lit d c = true) ∧
      (∀ d c x, legal d c → conflict d c x → ¬ (lit d c = true ∧ keep x = true))) ↔
    (untouched ∧ ∃ word : (d : D) → Word d,
      ∀ d x, conflict d (decode d (word d)) x → keep x = false)) := by
  classical
  intro D C K Word legal decode conflict keep untouched sound covers
  constructor
  · rintro ⟨lit, fixed, someColor, separate⟩
    have safeWord (d : D) : ∃ w, ∀ x, conflict d (decode d w) x → keep x = false := by
      obtain ⟨c, allowed, on⟩ := someColor d
      obtain ⟨w, rfl⟩ := covers d c allowed
      refine ⟨w, ?_⟩
      intro x adjacent
      cases hx : keep x with
      | false => rfl
      | true => exact False.elim (separate d _ x allowed adjacent ⟨on, hx⟩)
    exact ⟨fixed, fun d => Classical.choose (safeWord d),
      fun d => Classical.choose_spec (safeWord d)⟩
  · rintro ⟨fixed, word, safe⟩
    let color (d : D) := decode d (word d)
    refine ⟨fun d c => decide (c = color d), fixed, ?_, ?_⟩
    · intro d
      exact ⟨color d, sound d (word d), by simp⟩
    · rintro d c x _ adjacent ⟨on, used⟩
      have hc : c = color d := of_decide_eq_true on
      subst c
      have off := safe d x adjacent
      simp [off] at used
