import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-- Restrict a full coloring to the common neighborhood of part of a full clique.
    Its remaining clique vertices canonically label all available colors, and the
    relabeling preserves both equality and inequality of colors on the link. -/
theorem PEqualNP.Research.PlaneReceiverPaletteLink :
∀ {V : Type} {k : Nat} (edge : V → V → Prop) (row : Fin k → V)
    (keep : Finset (Fin k)) (color : V → Fin k),
    (∀ i j, i ≠ j → edge (row i) (row j)) →
    (∀ v w, edge v w → color v ≠ color w) →
    let L := {v : V // ∀ i, i ∉ keep → edge (row i) v}
    ∃ paint : L → {i : Fin k // i ∈ keep},
      (∀ x y : L, paint x = paint y ↔ color x.val = color y.val) ∧
      (∀ x y : L, edge x.val y.val → paint x ≠ paint y) ∧
      ∀ (i : Fin k) (x : L), x.val = row i → (paint x).val = i
    := by
  classical
  intro V k edge row keep color clique proper
  let label := fun i => color (row i)
  have inj : Function.Injective label := by
    intro i j hit
    by_contra h
    exact proper _ _ (clique i j h) hit
  let perm : Fin k ≃ Fin k := Equiv.ofBijective label ⟨inj, Finite.surjective_of_injective inj⟩
  let L := {v : V // ∀ i, i ∉ keep → edge (row i) v}
  have allowed (x : L) : perm.symm (color x.val) ∈ keep := by
    by_contra outside
    have edgeTo := x.property _ outside
    exact proper _ _ edgeTo (perm.apply_symm_apply (color x.val))
  let paint := fun x : L => (⟨perm.symm (color x.val), allowed x⟩ : {i : Fin k // i ∈ keep})
  refine ⟨paint, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro same
      exact perm.symm.injective (congrArg Subtype.val same)
    · intro same
      exact Subtype.ext (congrArg perm.symm same)
  · intro x y h same
    exact proper _ _ h (perm.symm.injective (congrArg Subtype.val same))
  · intro i x hx
    change perm.symm (color x.val) = i
    rw [hx]
    exact perm.symm_apply_apply i
