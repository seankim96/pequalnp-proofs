import PEqualNP.Research.PlaneAuxiliaryPackingBound

/-! Pay for first representative 1867. On all 52 positive inputs and negative row 46
alone the exact remaining OR cost is 17. Bit positions are the 44 available wires. -/
private def positives : List Nat := [1140858881, 1140858882, 2281709576, 2281710080, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 69632, 2818102657025, 2748779200528, 2748779200544, 7146825711744, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 7146826104960, 2748913811968, 3298670149640, 7696582443136, 3298535932160, 3298535932928, 8796095119376, 8796095119616, 8796229337600, 8796095121408, 8796097216544, 8796231434752, 8796097217536, 8796097220608, 137514450945, 4303355968, 8389632, 8390656, 3307208704002, 7696598171776, 3298551662592, 3298551664640, 274978570241, 38688260100, 33554688, 33558528]
private def packed : List Nat := [33558528, 3298551664640, 4303355968, 8796097220608, 3298535932928, 3298535932160, 2748913811968, 4295229504, 7696582443136, 2748779200528, 2818102657025, 69632, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 2281710080]
private def pivot : Nat := 3870773383746
private def cols := (List.finRange 44).map (fun (j : Fin 44) (x : Nat) => x.testBit j.val)
private def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 2]⟩,
  ⟨.or, [44, 3]⟩,
  ⟨.or, [45, 4]⟩,
  ⟨.or, [46, 5]⟩,
  ⟨.or, [47, 7]⟩,
  ⟨.or, [48, 8]⟩,
  ⟨.or, [49, 10]⟩,
  ⟨.or, [50, 11]⟩,
  ⟨.or, [51, 13]⟩,
  ⟨.or, [52, 14]⟩,
  ⟨.or, [53, 16]⟩,
  ⟨.or, [54, 18]⟩,
  ⟨.or, [55, 19]⟩,
  ⟨.or, [56, 23]⟩,
  ⟨.or, [57, 24]⟩,
  ⟨.or, [58, 25]⟩,
  ⟨.or, [59, 43]⟩], 60⟩

example (C : PEqualNP.CircuitLowerBounds.Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ positives, C.eval (cols.map (fun w => w p)) = true)
    (hn : C.eval (cols.map (fun w => w pivot)) = false) :
    17 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  have sub : ∀ p ∈ packed, p ∈ positives := by decide
  have bound := PEqualNP.Research.PlaneAuxiliaryPackingBound cols [] packed pivot (by
    intro i j ne w hw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
    have check : ∀ i j : Fin packed.length, i ≠ j → ∀ a : Fin 44,
        ((packed.getD i.val 0).testBit a.val = true) →
        ((packed.getD j.val 0).testBit a.val = true) → pivot.testBit a.val = true := by
      set_option maxRecDepth 10000 in decide
    exact check i j ne a) (by simp) C hm
    (by simpa using fun p h => hp p (sub p h)) (by simpa using hn)
  have size : packed.length = 18 := rfl
  omega

example : (∀ p ∈ positives, witness.eval (cols.map (fun w => w p)) = true) ∧
    witness.eval (cols.map (fun w => w pivot)) = false ∧ witness.gates.length = 17 := by
  set_option maxRecDepth 12000 in decide
