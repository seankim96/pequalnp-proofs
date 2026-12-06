import PEqualNP.Defs.MetaComplexityLgpMono

/-! A new AND can destroy a negative-pair CNF packing witness only across
the two opposite operand patterns. It destroys the pair exactly when every
old positive contained in the union requires both operands. -/

theorem PEqualNP.Research.PlaneAndGrantLostPairs :
  ∀ {ι : Type} (positives : List (ι → Prop)) (x y : ι → Prop) (a b : ι),
    let covered := fun {α : Type} (p u v : α → Prop) => ∀ i, p i → u i ∨ v i
    let extend := fun (r : ι → Prop) (i : Option ι) =>
      i.elim (r a ∧ r b) r
    (∃ p ∈ positives, covered p x y) →
    ((¬ ∃ p ∈ positives, covered (extend p) (extend x) (extend y)) ↔
      (((x a ∧ ¬ x b) ∧ (¬ y a ∧ y b)) ∨ ((¬ x a ∧ x b) ∧ (y a ∧ ¬ y b))) ∧
      ∀ p ∈ positives, covered p x y → p a ∧ p b) := by
  classical
  intro ι positives x y a b covered extend old
  have lift (p : ι → Prop) :
      covered (extend p) (extend x) (extend y) ↔
      covered p x y ∧ (p a ∧ p b → (x a ∧ x b) ∨ (y a ∧ y b)) := by
    constructor
    · intro h
      exact ⟨fun k => h (some k), h none⟩
    · rintro ⟨orig,extra⟩ i
      cases i with
      | none => exact extra
      | some k => exact orig k
  constructor
  · intro lost
    have both : ∀ p ∈ positives, covered p x y → p a ∧ p b := by
      intro p hp h
      by_contra no
      exact lost ⟨p,hp,(lift p).2 ⟨h,fun z => (no z).elim⟩⟩
    obtain ⟨p,hp,h⟩ := old
    obtain ⟨ha,hb⟩ := both p hp h
    have xa := h a ha
    have xb := h b hb
    have neither : ¬ ((x a ∧ x b) ∨ (y a ∧ y b)) :=
      fun z => lost ⟨p,hp,(lift p).2 ⟨h,fun _ => z⟩⟩
    exact ⟨by tauto,both⟩
  · rintro ⟨opposite,both⟩ ⟨p,hp,h⟩
    obtain ⟨old,extra⟩ := (lift p).1 h
    have one := extra (both p hp old)
    tauto
