import Mathlib.Data.Fintype.EquivFin

/-- Two full cliques in a properly colored graph induce a perfect matching
    of compatible vertex pairs, fixing every shared vertex. -/
theorem PEqualNP.Research.PlaneReceiverCliqueMatching :
∀ {V : Type} {k : Nat} (edge : V → V → Prop) (left right : Fin k → V)
    (color : V → Fin k),
    (∀ i j, i ≠ j → edge (left i) (left j)) →
    (∀ i j, i ≠ j → edge (right i) (right j)) →
    (∀ v w, edge v w → color v ≠ color w) →
    ∃ perm : Fin k ≃ Fin k,
      (∀ i j, perm i = j ↔ color (left i) = color (right j)) ∧
      (∀ i, ¬ edge (left i) (right (perm i))) ∧
      ∀ i j, left i = right j → perm i = j
    := by
  classical
  intro V k edge left right color hl hr proper
  have label (row : Fin k → V) (h : ∀ i j, i ≠ j → edge (row i) (row j)) :
      Function.Bijective (fun i => color (row i)) := by
    have inj : Function.Injective (fun i => color (row i)) := by
      intro i j e
      by_contra ne
      exact proper _ _ (h i j ne) e
    exact ⟨inj, Finite.surjective_of_injective inj⟩
  let a := Equiv.ofBijective (fun i => color (left i)) (label left hl)
  let b := Equiv.ofBijective (fun i => color (right i)) (label right hr)
  let perm := a.trans b.symm
  have eqv (i j) : perm i = j ↔ color (left i) = color (right j) := by
    change b.symm (a i) = j ↔ a i = b j
    exact b.symm_apply_eq
  refine ⟨perm, eqv, ?_, ?_⟩
  · intro i h
    exact proper _ _ h ((eqv i _).mp rfl)
  · intro i j h
    exact (eqv i j).mpr (congrArg color h)
