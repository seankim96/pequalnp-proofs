import PEqualNP.Research.PlanePivotBallMultiplicity

open PEqualNP.CircuitLowerBounds

/-- Separating the weight-two rows from the weight-one rows on three bits
requires at least two binary OR gates, even with unlimited binary AND gates. -/
example (C : Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ ([3, 5, 6] : List Nat), C.eval ((List.range 3).map (fun j => p.testBit j)) = true)
    (hn : ∀ n ∈ ([1, 2, 4] : List Nat), C.eval ((List.range 3).map (fun j => n.testBit j)) = false) :
    2 ≤ (C.gates.filter (fun g => GateOp.rec (motive := fun _ => Bool)
      false true false (fun _ => false) false g.op)).length := by
  by_contra! few
  apply Nat.not_succ_le_self 2
  apply PEqualNP.Research.PlanePivotBallMultiplicity 3 1 [3, 5, 6] [1, 2, 4]
    C mono hp hn (by omega) 0 2 (by decide)
  · intro n h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨[3, 5], by decide, by decide⟩
    · exact ⟨[3, 6], by decide, by decide⟩
    · exact ⟨[5, 6], by decide, by decide⟩
  · intro ns sub size
    obtain rfl := sub.eq_of_length size
    exact ⟨[3, 5, 6], by decide, by decide⟩

/-- For these rows even repeated choices of positives cannot produce a
three-element packing witnessed by only two pivots. -/
example :
    let pos (i : Fin 3) := ([3, 5, 6] : List Nat)[i.val]!
    let neg (i : Fin 3) := ([1, 2, 4] : List Nat)[i.val]!
    let seen (a b i j : Fin 3) :=
      let common := pos i &&& pos j
      (common &&& neg a = common) ∨ (common &&& neg b = common)
    ∀ a b i j l : Fin 3, ¬ (seen a b i j ∧ seen a b i l ∧ seen a b j l) := by
  decide
