import PEqualNP.Defs.MetaComplexityLgpMono

/-! Free OR wires can change clause width. They preserve the minimum number
of monotone CNF clauses. Translate the literal addresses in either direction,
uniformly for every row of the given width, including out-of-range reads. -/
namespace PEqualNP.Research.PlaneOrGrantsPreserveClauseCount.Core

private def grant (x : List Bool) (j : Nat × Nat) :=
  x ++ [x.getD j.1 false || x.getD j.2 false]
private def evalCNF (x : List Bool) (cs : List (List Nat)) :=
  cs.all (fun c => c.any (fun i => x.getD i false))
private def down (n : Nat) (j : Nat × Nat) (i : Nat) :=
  if i = n then [j.1,j.2] else [i]
private def up (n i : Nat) := if i < n then i else i+1

private theorem readDown (x : List Bool) (j : Nat × Nat) (i : Nat) :
    (down x.length j i).any (fun k => x.getD k false) = (grant x j).getD i false := by
  rcases lt_trichotomy i x.length with h | rfl | h
  · simp [down,ne_of_lt h,grant,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · simp [down,grant,List.getD_eq_getElem?_getD]
  · have hh : (grant x j).length ≤ i := by simp [grant]; omega
    simp [down,ne_of_gt h,List.getD_eq_getElem?_getD,List.getElem?_eq_none hh,
      List.getElem?_eq_none (Nat.le_of_lt h)]

private theorem readUp (x : List Bool) (j : Nat × Nat) (i : Nat) :
    (grant x j).getD (up x.length i) false = x.getD i false := by
  by_cases h : i < x.length
  · simp [up,h,grant,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · have h' : (grant x j).length ≤ i+1 := by simp [grant]; omega
    simp [up,h,List.getD_eq_getElem?_getD,List.getElem?_eq_none h',
      List.getElem?_eq_none (Nat.le_of_not_gt h)]

private def fits (f : List Bool → Bool) (n m : Nat) (js : List (Nat × Nat)) :=
  ∃ cs : List (List Nat), cs.length = m ∧
    ∀ x : List Bool, x.length = n → evalCNF (js.foldl grant x) cs = f x

private theorem strip (f : List Bool → Bool) (n m : Nat) (js : List (Nat × Nat)) :
    fits f n m js ↔ fits f n m [] := by
  induction js using List.reverseRecOn with
  | nil => rfl
  | append_singleton js j ih =>
    have len (x : List Bool) : (js.foldl grant x).length = x.length + js.length := by
      clear ih
      induction js generalizing x with
      | nil => simp
      | cons j js h => simp [List.foldl_cons,h,grant,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    apply Iff.trans _ ih
    constructor
    · rintro ⟨cs,hc,ok⟩
      refine ⟨cs.map (fun c => c.flatMap (down (n + js.length) j)), by simpa using hc, ?_⟩
      intro x hx
      have e := ok x hx
      rw [List.foldl_append] at e
      rw [← e, ← hx, ← len]
      simp only [evalCNF,List.foldl_cons,List.foldl_nil,List.all_map,List.any_flatMap,Function.comp_def,readDown]
    · rintro ⟨cs,hc,ok⟩
      refine ⟨cs.map (fun c => c.map (up (n + js.length))), by simpa using hc, ?_⟩
      intro x hx
      rw [← ok x hx,List.foldl_append,← hx,← len]
      simp only [evalCNF,List.foldl_cons,List.foldl_nil,List.all_map,List.any_map,Function.comp_def,readUp]

end PEqualNP.Research.PlaneOrGrantsPreserveClauseCount.Core

open PEqualNP.Research.PlaneOrGrantsPreserveClauseCount.Core in
theorem PEqualNP.Research.PlaneOrGrantsPreserveClauseCount :
  ∀ (n m : Nat) (joins : List (Nat × Nat)) (f : List Bool → Bool),
    let fits := fun (js : List (Nat × Nat)) =>
      ∃ cs : List (List Nat), cs.length = m ∧ ∀ x : List Bool, x.length = n →
        let bank := js.foldl (fun w j => w ++ [w.getD j.1 false || w.getD j.2 false]) x
        cs.all (fun c => c.any (fun i => bank.getD i false)) = f x
    fits joins ↔ fits [] := by
  intro n m joins f
  exact strip f n m joins
