import PEqualNP.Defs.MetaComplexityLgpMono

/-! Compile a monotone suffix against selected wires of a different prefix.
The wire selection and the compiled circuit are fixed across all rows. The
simulation can increase bits on positive rows and decrease them on negatives. -/
namespace PEqualNP.Research.PlaneSignedBankSubstitution.Core
open PEqualNP.CircuitLowerBounds

private def wire {m n : Nat} (f : Fin m → Fin n) (i : Nat) : Nat :=
  if h : i < m then (f ⟨i,h⟩).val else n + (i - m)

private def rename {m n : Nat} (f : Fin m → Fin n) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wire f)⟩

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem bankLength (gs : List Gate) (xs : List Bool) :
    (gs.foldl step xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih => simp [ih, step]; omega

private def agrees (label a b : Bool) : Prop := a = label → b = label

private theorem gateAgrees (op : GateOp) (mono : op = .and ∨ op = .or)
    (is : List Nat) (x y : Nat → Bool) (label : Bool)
    (h : ∀ i, agrees label (x i) (y i)) :
    agrees label (op.eval (is.map x)) (op.eval (is.map y)) := by
  rcases mono with rfl | rfl <;> cases label <;>
    simp_all [agrees, GateOp.eval, List.all_map, List.any_map] <;> grind

private theorem run {m n : Nat} (f : Fin m → Fin n) (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (xs ys : List Bool) (label : Bool) (hx : m ≤ xs.length)
    (hlen : ys.length + m = xs.length + n)
    (h : ∀ i, agrees label (xs.getD i false) (ys.getD (wire f i) false)) :
    ∀ i, agrees label ((gs.foldl step xs).getD i false)
      (((gs.map (rename f)).foldl step ys).getD (wire f i) false) := by
  induction gs generalizing xs ys with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun e he => hm e (List.mem_cons_of_mem _ he)) (step xs g) (step ys (rename f g))
    · simp [step]; omega
    · simp [step]; omega
    · intro i
      by_cases hi : i < xs.length
      · have hj : wire f i < ys.length := by
          unfold wire
          split
          · have := (f ⟨i,by assumption⟩).isLt; omega
          · omega
        unfold step
        rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj]
        exact h i
      · have hw : wire f i = n + (i - m) := by simp [wire, show ¬ i < m by omega]
        unfold step
        rw [hw, List.getD_append_right _ _ _ _ (by omega),
          List.getD_append_right _ _ _ _ (by omega), show n + (i-m) - ys.length = i-xs.length by omega]
        cases i - xs.length with
        | zero =>
          simpa [rename, List.map_map, Function.comp_def] using
            gateAgrees g.op (hm g (by simp)) g.inputs (fun i => xs.getD i false)
              (fun i => ys.getD (wire f i) false) label h
        | succ j => simp [agrees]

end PEqualNP.Research.PlaneSignedBankSubstitution.Core

open PEqualNP.CircuitLowerBounds PEqualNP.Research.PlaneSignedBankSubstitution.Core in
theorem PEqualNP.Research.PlaneSignedBankSubstitution :
  ∀ (m n : Nat) (P C : PEqualNP.CircuitLowerBounds.Circuit)
    (f : Fin m → Fin (n + P.size)),
    PEqualNP.MetaComplexity.Monotone2 P → PEqualNP.MetaComplexity.Monotone2 C →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      D.gates.map PEqualNP.CircuitLowerBounds.Gate.op =
        P.gates.map PEqualNP.CircuitLowerBounds.Gate.op ++ C.gates.map PEqualNP.CircuitLowerBounds.Gate.op ∧
      ∀ (xs ys : List Bool) (label : Bool), xs.length = m → ys.length = n →
        (∀ i : Fin m, xs.getD i.val false = label → (P.wires ys).getD (f i).val false = label) →
        C.eval xs = label → D.eval ys = label := by
  intro m n P C f mp mc
  refine ⟨⟨P.gates ++ C.gates.map (rename f), wire f C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hp | hs
    · exact mp g hp
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
      simpa [rename] using mc e he
  · simp [List.map_map, Function.comp_def, rename]
  · intro xs ys label hx hy h
    have len : (P.wires ys).length = n + P.size := by
      change (P.gates.foldl step ys).length = n + P.gates.length
      rw [bankLength, hy]
    have initial : ∀ i, agrees label (xs.getD i false) ((P.wires ys).getD (wire f i) false) := by
      intro i
      by_cases hi : i < m
      · simpa [agrees, wire, hi] using h ⟨i,hi⟩
      · simp [wire, hi, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : xs.length ≤ i),
          List.getElem?_eq_none (by omega : (P.wires ys).length ≤ n + P.size + (i-m)), agrees]
    change agrees label ((C.gates.foldl step xs).getD C.output false)
      (((P.gates ++ C.gates.map (rename f)).foldl step ys).getD (wire f C.output) false)
    rw [List.foldl_append]
    exact
      run f C.gates (fun g hg => by simpa using (mc g hg).1) xs (P.wires ys) label
        (by omega) (by omega) initial C.output
