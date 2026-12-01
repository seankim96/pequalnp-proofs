import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.List.Forall2

namespace PEqualNP.Research

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem readOrder {a b : List Bool} (h : List.Forall₂ (· ≤ ·) a b) (i : Nat) :
    a.getD i false ≤ b.getD i false := by
  induction h generalizing i with
  | nil => simp
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

private theorem propagate (gates : List Gate)
    (ok : ∀ g ∈ gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    {a b : List Bool} (h : List.Forall₂ (· ≤ ·) a b) :
    let step := fun (w : List Bool) (g : Gate) =>
      w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
    List.Forall₂ (· ≤ ·) (gates.foldl step a) (gates.foldl step b) := by
  induction gates generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun v hv => ok v (by simp [hv]))
    apply List.rel_append h
    apply List.Forall₂.cons _ List.Forall₂.nil
    rcases ok g (by simp) with eq | eq
    · simp only [eq, GateOp.eval, Bool.le_iff_imp, List.all_eq_true, List.mem_map]
      intro ha x hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact (Bool.le_iff_imp.mp (readOrder h i)) (ha _ ⟨i, hi, rfl⟩)
    · simp only [eq, GateOp.eval, Bool.le_iff_imp, List.any_eq_true, List.mem_map]
      rintro ⟨_, ⟨i, hi, rfl⟩, hit⟩
      exact ⟨_, ⟨i, hi, rfl⟩, (Bool.le_iff_imp.mp (readOrder h i)) hit⟩

/-- A separator for source rows remains a separator after signed substitution of its
input bank. Every wire, including reused intermediate results, follows the row order. -/
theorem PlaneSignedCircuitTransport
    (C : PEqualNP.CircuitLowerBounds.Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (src dst : Nat → List Bool) (positive : Nat → Bool)
    (ordered : ∀ i, if positive i then List.Forall₂ (· ≤ ·) (src i) (dst i)
                         else List.Forall₂ (· ≤ ·) (dst i) (src i)) :
    (∀ i j, if positive i then (C.wires (src i)).getD j false ≤ (C.wires (dst i)).getD j false
            else (C.wires (dst i)).getD j false ≤ (C.wires (src i)).getD j false) ∧
    ((∀ i, C.eval (src i) = positive i) → ∀ i, C.eval (dst i) = positive i) := by
  have ok : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    simpa using (mono g hg).1
  constructor
  · intro i j
    have o := ordered i
    cases e : positive i <;> simp [e] at o ⊢ <;> exact readOrder (propagate C.gates ok o) j
  · intro h i
    have o := ordered i
    have srcHit := h i
    cases e : positive i <;> simp [e] at o srcHit ⊢
    · have le := readOrder (propagate C.gates ok o) C.output
      change C.eval (dst i) ≤ C.eval (src i) at le
      cases ed : C.eval (dst i) <;> simp_all [Bool.le_iff_imp]
    · have le := readOrder (propagate C.gates ok o) C.output
      change C.eval (src i) ≤ C.eval (dst i) at le
      cases ed : C.eval (dst i) <;> simp_all [Bool.le_iff_imp]

end PEqualNP.Research
