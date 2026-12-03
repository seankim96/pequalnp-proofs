import PEqualNP.Research.PlanePivotColoringOrBound
import Mathlib.Data.Fintype.Pigeonhole

-- The four negative masks erase both rails of one bit and enable every other rail.
private def positives : List Nat := [85, 86, 89, 90, 101, 102, 105, 106, 149, 150, 153, 154, 165, 166, 169, 170]
private def negatives : List Nat := [252, 243, 207, 63]
private def row (i : Fin 4) := negatives.getD i.val 0
private def witnesses (i j : Fin 4) : List Nat :=
  ([[85, 86, 86, 86], [85, 86, 89, 90], [85, 86, 101, 102], [85, 86, 149, 150], [85, 89, 86, 90], [85, 89, 89, 89], [85, 89, 101, 105], [85, 89, 149, 153], [85, 101, 86, 102], [85, 101, 89, 105], [85, 101, 101, 101], [85, 101, 149, 165], [85, 149, 86, 150], [85, 149, 89, 153], [85, 149, 101, 165], [85, 149, 149, 149]] : List (List Nat)).getD (4 * i.val + j.val) []

example (C : PEqualNP.CircuitLowerBounds.Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ positives, C.eval ((List.range 8).map (fun j => p.testBit j)) = true)
    (hn : ∀ n ∈ negatives, C.eval ((List.range 8).map (fun j => n.testBit j)) = false) :
    3 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  apply PEqualNP.Research.PlanePivotColoringOrBound 8 2 positives negatives _ _ C hm hp hn
  · intro n h
    refine ⟨[85,170],by decide,?_⟩
    simp only [negatives,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · intro color
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 4 => color (row i)) (by decide)
    have member : ∀ i : Fin 4, row i ∈ negatives := by decide
    refine ⟨row i,member i,row j,member j,eq,witnesses i j,?_,?_⟩
    · exact (by decide : ∀ a b : Fin 4, ∀ t : Fin 4, (witnesses a b).getD t.val 0 ∈ positives) i j
    · exact (by decide : ∀ a b : Fin 4, a ≠ b → ∀ l m : Fin 4, l ≠ m →
        [row a,row b].any (fun n =>
          let common := (witnesses a b).getD l.val 0 &&& (witnesses a b).getD m.val 0
          decide (common &&& n = common)) = true) i j ne
