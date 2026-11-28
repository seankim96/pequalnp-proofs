import Init

/-- In a monotone implementation of a positive DNF, occurrences outside every satisfied term may be cleared independently. -/
theorem PEqualNP.Research.PlaneIncidencePortPruning :
∀ {V P : Type} (terms : (V → Prop) → Prop) (source : P → V)
    (C : (P → Prop) → Prop),
    let hit := fun x : V → Prop => ∃ t, terms t ∧ ∀ v, t v → x v
    let live := fun (x : V → Prop) (v : V) =>
      ∃ t, terms t ∧ t v ∧ ∀ w, t w → x w
    (∀ a b, (∀ p, a p → b p) → C a → C b) →
    (∀ x, C (fun p => x (source p)) ↔ hit x) →
    ∀ (x : V → Prop) (ports : P → Prop),
      (∀ p, live x (source p) → ports p) →
      (∀ p, ports p → x (source p)) →
      (C ports ↔ hit x) := by
  intro V P terms source C hit live mono computes x ports keep bounded
  constructor
  · intro accepted
    exact (computes x).mp (mono ports _ bounded accepted)
  · rintro ⟨term, allowed, present⟩
    have onTerm : hit term := ⟨term, allowed, fun _ h => h⟩
    have acceptsTerm := (computes term).mpr onTerm
    apply mono (fun p => term (source p)) ports _ acceptsTerm
    intro p hp
    exact keep p ⟨term, allowed, hp, present⟩
