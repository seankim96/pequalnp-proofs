import PEqualNP.Defs.MetaComplexityLgpMono

/-! A batch of possible granted wires admits one optimistic wire on labelled
test inputs. Every circuit that works for one member works, with exactly the
same gates and output, for the envelope of the batch. -/
namespace PEqualNP.Research.PlaneSignedGrantEnvelope.Core
open PEqualNP.CircuitLowerBounds

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def below (u v : List Bool) :=
  u.length = v.length ∧ ∀ i, u.getD i false = true → v.getD i false = true

private theorem snoc {u v : List Bool} (h : below u v) {a b : Bool}
    (ab : a = true → b = true) : below (u ++ [a]) (v ++ [b]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  by_cases hi : i < u.length
  · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (h.1 ▸ hi)]
    exact h.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by rw [← h.1]; omega), ← h.1]
    cases i - u.length with
    | zero => exact ab
    | succ j => simp

private theorem run (gs : List Gate) (mono : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {u v : List Bool} (h : below u v) : below (gs.foldl step u) (gs.foldl step v) := by
  induction gs generalizing u v with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun e he => mono e (List.mem_cons_of_mem _ he))
    apply snoc h
    rcases mono g (by simp) with op | op
    · simp only [op, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_def, id_eq]
      exact fun all i hi => h.2 i (all i hi)
    · simp only [op, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_def, id_eq]
      exact fun ⟨i,hi,yes⟩ => ⟨i,hi,h.2 i yes⟩

private theorem lastInput (C : Circuit) (m : PEqualNP.MetaComplexity.Monotone2 C)
    (xs : List Bool) {a b : Bool} (ab : a = true → b = true) :
    C.eval (xs ++ [a]) = true → C.eval (xs ++ [b]) = true := by
  exact (run C.gates (fun g hg => by simpa using (m g hg).1)
    (snoc (u := xs) (v := xs) ⟨rfl,fun _ => id⟩ ab)).2 C.output

end PEqualNP.Research.PlaneSignedGrantEnvelope.Core

open PEqualNP.Research.PlaneSignedGrantEnvelope.Core in
theorem PEqualNP.Research.PlaneSignedGrantEnvelope :
  ∀ (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 C →
  ∀ (rows : Nat → List Bool) (target : Nat → Bool) (family : List (Nat → Bool))
    (f : Nat → Bool), f ∈ family →
    (∀ r, C.eval (rows r ++ [f r]) = target r) →
    ∀ r, C.eval (rows r ++ [if target r then family.any (fun w => w r)
                            else family.all (fun w => w r)]) = target r := by
  intro C mono rows target family f mem correct r
  have good := correct r
  cases hr : target r with
  | true =>
    simp only [hr, ite_true] at good ⊢
    exact lastInput C mono (rows r) (fun hf => List.any_eq_true.mpr ⟨f,mem,hf⟩) good
  | false =>
    simp only [hr, Bool.false_eq_true, ite_false] at good ⊢
    apply Bool.eq_false_iff.mpr
    intro bad
    have contra := lastInput C mono (rows r)
      (fun h => List.all_eq_true.mp h f mem) bad
    simp [good] at contra
