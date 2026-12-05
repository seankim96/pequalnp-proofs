import PEqualNP.Defs.MetaComplexityLgpMono

/-! Minimum width of a monotone clause accepting all 52 flags and rejecting
negative pivot 41, on the Case 35 bank with OR ranks (14,176,2641). -/

theorem PEqualNP.Research.PlaneCase35R176PivotWidth :
  let positive : Fin 52 → BitVec 46 := fun i => (#[52777698992129, 35185512947714, 35186653798408, 35186653798912, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 69632, 29206381723649, 2748779200528, 2748779200544, 42331197800576, 67371010, 262176, 4295229504, 17592186306816, 2753074561028, 2753074561088, 42331198193792, 2748913811968, 3298670149640, 42880954531968, 20890721976576, 3298535932928, 2097168, 17592188141824, 136315392, 2099200, 4194336, 138412544, 4195328, 4198400, 26525793517569, 4303355968, 8389632, 8390656, 3307208704002, 42880970260608, 3298551662592, 3298551664640, 17867164614657, 38688260100, 17592219599104, 33558528] : Array (BitVec 46))[i.val]!
  let pivot : BitVec 46 := 20912666628673
  let separates := fun (m : Nat) (wire : Fin m → Fin 46) =>
    (∀ a, ∃ i, (positive a).getLsbD (wire i).val = true) ∧
    (∀ i, pivot.getLsbD (wire i).val = false)
  (∃ wire, separates 17 wire) ∧ (∀ m, (∃ wire, separates m wire) → 17 ≤ m) := by
  intro positive pivot separates
  constructor
  · let wire : Fin 17 → Fin 46 := fun i => (#[45, 39, 1, 2, 3, 4, 5, 8, 10, 11, 16, 18, 21, 22, 23, 24, 25] : Array (Fin 46))[i.val]!
    exact ⟨wire, (by decide : separates 17 wire)⟩
  · intro m ⟨wire, hits, misses⟩
    let flag : Fin 17 → Fin 52 := fun i => (#[51, 47, 41, 39, 34, 30, 22, 27, 15, 11, 10, 28, 31, 6, 8, 4, 29] : Array (Fin 52))[i.val]!
    let diff (i : Fin 17) := positive (flag i) &&& ~~~pivot
    have disjoint : ∀ i j, i ≠ j → diff i &&& diff j = 0 := by decide
    classical
    let pick (i : Fin 17) := (hits (flag i)).choose
    have onDiff (i : Fin 17) : (diff i).getLsbD (wire (pick i)).val = true := by
      have ht := (hits (flag i)).choose_spec
      change (positive (flag i)).getLsbD (wire (pick i)).val = true at ht
      have hf := misses (pick i)
      unfold diff
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, ht, hf, decide_eq_true (wire (pick i)).isLt]
      rfl
    have inj : Function.Injective pick := by
      intro i j eq
      by_contra ne
      have hi := onDiff i
      rw [eq] at hi
      have hj := onDiff j
      have hz := congrArg (fun x : BitVec 46 => x.getLsbD (wire (pick j)).val) (disjoint i j ne)
      change (diff i &&& diff j).getLsbD _ = (0 : BitVec 46).getLsbD _ at hz
      rw [BitVec.getLsbD_and, hi, hj] at hz
      simp at hz
    simpa using Fintype.card_le_of_injective pick inj
