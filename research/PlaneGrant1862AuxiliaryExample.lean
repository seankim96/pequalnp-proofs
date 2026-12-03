import PEqualNP.Research.PlaneAuxiliaryPackingBound

/-! Case 35 with first OR 1862. Either negative row supplies a 19-point packing.
Every additional wire false on the chosen row may hit at most one packed point. -/
private def pack : Bool → List Nat
  | false => [38688260100, 12094644684800, 8796101412864, 138412544, 8796095121408, 3298535932928, 3298535932160, 2748913811968, 67371010, 7696582443136, 2748779200544, 2818102657025, 69632, 4295032896, 2748779200528, 3298670149640, 8796093057024, 4294983684, 2281710080]
  | true => [33558528, 38688260100, 12094644684800, 8796101412864, 138412544, 8796095121408, 3298535932928, 33554688, 3298670149640, 2748913811968, 4295229504, 7696582443136, 2748779200544, 2748779200528, 274978570241, 4295032896, 8796093057024, 67125250, 2281710080]
private def pivot : Bool → Nat
  | false => 12649418131974
  | true => 12683811359298
private def base := (List.finRange 44).map (fun (k : Fin 44) (x : Nat) => x.testBit k.val)

private theorem auxiliary (row : Bool) (extra : List (Nat → Bool))
    (sparse : ∀ w ∈ extra, w (pivot row) = false → ∀ i j : Fin (pack row).length,
      w ((pack row).getD i.val 0) = true → w ((pack row).getD j.val 0) = true → i = j)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ pack row, C.eval ((base ++ extra).map (fun w => w p)) = true)
    (hn : C.eval ((base ++ extra).map (fun w => w (pivot row))) = false) :
    18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  have bound := PEqualNP.Research.PlaneAuxiliaryPackingBound base extra (pack row) (pivot row) (by
    intro i j ne w hw
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hw
    have ok : ∀ r : Bool, ∀ a b : Fin (pack r).length, a ≠ b → ∀ k : Fin 44,
        ((pack r).getD a.val 0).testBit k.val = true →
        ((pack r).getD b.val 0).testBit k.val = true → (pivot r).testBit k.val = true := by
      set_option maxRecDepth 10000 in decide
    exact ok row i j ne k) sparse C hm hp hn
  have size : (pack row).length = 19 := by cases row <;> rfl
  omega


-- Second representative 771 is the OR of existing wires 30 and 42.
private def grant (x : Nat) := x.testBit 30 || x.testBit 42

example (row : Bool) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ pack row, C.eval ((base ++ [grant]).map (fun w => w p)) = true)
    (hn : C.eval ((base ++ [grant]).map (fun w => w (pivot row))) = false) :
    18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  apply auxiliary row [grant] _ C hm hp hn
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  cases row <;> decide
