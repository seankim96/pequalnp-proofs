import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Research.PlaneGrantInputReindex.Core
open PEqualNP.CircuitLowerBounds

private def wire {n : Nat} (f : Fin n → Fin n) (i : Nat) : Nat :=
  if h : i < n then (f ⟨i, h⟩).val else i

private def renameGate {n : Nat} (f : Fin n → Fin n) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wire f)⟩

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem run {n : Nat} (f : Fin n → Fin n) (gs : List Gate)
    (xs ys : List Bool) (hn : n ≤ xs.length) (hlen : xs.length = ys.length)
    (rel : ∀ i, xs.getD i false = ys.getD (wire f i) false) :
    ∀ i, (gs.foldl step xs).getD i false =
      ((gs.map (renameGate f)).foldl step ys).getD (wire f i) false := by
  induction gs generalizing xs ys with
  | nil => exact rel
  | cons g gs ih =>
    have vals : g.inputs.map (fun i => xs.getD i false) =
        (g.inputs.map (wire f)).map (fun i => ys.getD i false) := by
      simp only [List.map_map]
      exact List.map_congr_left fun i _ => rel i
    apply ih (step xs g) (step ys (renameGate f g))
    · simp [step]; omega
    · simp [step, hlen]
    · intro i
      by_cases hi : i < xs.length
      · have hj : wire f i < ys.length := by
          unfold wire
          split
          · exact Nat.lt_of_lt_of_le (Fin.isLt _) (hlen ▸ hn)
          · omega
        unfold step
        rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj]
        exact rel i
      · have same : wire f i = i := by simp [wire, show ¬ i < n by omega]
        unfold step
        rw [same, List.getD_append_right _ _ _ _ (by omega),
          List.getD_append_right _ _ _ _ (by omega), hlen]
        simp only [renameGate, vals]

end PEqualNP.Research.PlaneGrantInputReindex.Core

open PEqualNP.CircuitLowerBounds PEqualNP.Research.PlaneGrantInputReindex.Core in
theorem PEqualNP.Research.PlaneGrantInputReindex :
  ∀ (n : Nat) (f : Fin n → Fin n) (C : PEqualNP.CircuitLowerBounds.Circuit),
    PEqualNP.MetaComplexity.Monotone2 C →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      D.size = C.size ∧ D.gates.map PEqualNP.CircuitLowerBounds.Gate.op =
        C.gates.map PEqualNP.CircuitLowerBounds.Gate.op ∧
      ∀ xs ys : List Bool, xs.length = n → ys.length = n →
        (∀ i : Fin n, xs.getD i.val false = ys.getD (f i).val false) →
        C.eval xs = D.eval ys := by
  intro n f C hm
  refine ⟨⟨C.gates.map (renameGate f), wire f C.output⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    simpa [renameGate] using hm e he
  · simp [Circuit.size]
  · simp [List.map_map, Function.comp_def, renameGate]
  · intro xs ys hx hy h
    apply run f C.gates xs ys (by omega) (by omega) _ C.output
    intro i
    by_cases hi : i < n
    · simpa [wire, hi] using h ⟨i,hi⟩
    · simp [wire, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : xs.length ≤ i),
        List.getElem?_eq_none (by omega : ys.length ≤ i)]
