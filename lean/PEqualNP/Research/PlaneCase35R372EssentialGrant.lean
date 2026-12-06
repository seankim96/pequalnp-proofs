import PEqualNP.Defs.MetaComplexityLgpMono

/-! At pivot 48 the sole third survivor at (14,372) reduces the minimum
separating clause width by exactly one. Two disjoint flag packings certify
the respective optima, with and without access to the last wire. -/

private theorem packing {m k : Nat} (pos : Fin 52 → BitVec 46) (pivot mask : BitVec 46)
    (wire : Fin m → Fin 46) (flag : Fin k → Fin 52)
    (hits : ∀ a, ∃ i, (pos a).getLsbD (wire i).val = true)
    (miss : ∀ i, pivot.getLsbD (wire i).val = false)
    (access : ∀ i, mask.getLsbD (wire i).val = true)
    (disj : ∀ i j, i ≠ j →
      ((pos (flag i) &&& ~~~pivot &&& mask) &&& (pos (flag j) &&& ~~~pivot &&& mask)) = 0) :
    k ≤ m := by
  classical
  let pick (i : Fin k) := (hits (flag i)).choose
  have onDiff (i : Fin k) :
      (pos (flag i) &&& ~~~pivot &&& mask).getLsbD (wire (pick i)).val = true := by
    have ht := (hits (flag i)).choose_spec
    change (pos (flag i)).getLsbD (wire (pick i)).val = true at ht
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, ht, miss, access,
        decide_eq_true (wire (pick i)).isLt]
    rfl
  have inj : Function.Injective pick := by
    intro i j eq
    by_contra ne
    have hz := congrArg (fun x : BitVec 46 => x.getLsbD (wire (pick j)).val) (disj i j ne)
    have hi' := onDiff i
    rw [eq] at hi'
    rw [BitVec.getLsbD_and, hi', onDiff] at hz
    simp at hz
  simpa using Fintype.card_le_of_injective pick inj

theorem PEqualNP.Research.PlaneCase35R372EssentialGrant :
  let positive : Fin 52 → BitVec 46 := fun i => (#[52777698992129, 35185512947714, 35186653798408, 35186653798912, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 17592320327688, 17592186109968, 17596481077312, 17592186114048, 29206381723649, 2748779200528, 2748779200544, 42331197800576, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 42331198193792, 2748913811968, 3298670149640, 42880954531968, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 4198400, 26525793517569, 4303355968, 8389632, 8390656, 3307208704002, 42880970260608, 3298551662592, 3298551664640, 17867164614657, 38688260100, 33554688, 33558528] : Array (BitVec 46))[i.val]!
  let pivot : BitVec 46 := 21445511154182
  let separates := fun (mask : BitVec 46) (m : Nat) (wire : Fin m → Fin 46) =>
    (∀ a, ∃ i, (positive a).getLsbD (wire i).val = true) ∧
    (∀ i, pivot.getLsbD (wire i).val = false) ∧
    (∀ i, mask.getLsbD (wire i).val = true)
  ∀ full : Bool,
    let mask : BitVec 46 := if full then 70368744177663 else 35184372088831
    let width : Nat := if full then 18 else 19
    (∃ wire, separates mask width wire) ∧
      (∀ m, (∃ wire, separates mask m wire) → width ≤ m) := by
  intro positive pivot separates full
  cases full <;> intro mask width
  · constructor
    · let wire : Fin 19 → Fin 46 := fun i => (#[0, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25] : Array (Fin 46))[i.val]!
      exact ⟨wire, (by decide : separates mask width wire)⟩
    · intro m ⟨wire,hits,miss,access⟩
      let flag : Fin 19 → Fin 52 := fun i => (#[49, 46, 43, 37, 35, 31, 30, 27, 20, 29, 18, 16, 15, 14, 17, 28, 11, 5, 3] : Array (Fin 52))[i.val]!
      exact packing positive pivot mask wire flag hits miss access (by decide)
  · constructor
    · let wire : Fin 18 → Fin 46 := fun i => (#[0, 3, 4, 5, 6, 8, 10, 12, 14, 15, 18, 19, 21, 22, 23, 24, 25, 45] : Array (Fin 46))[i.val]!
      exact ⟨wire, (by decide : separates mask width wire)⟩
    · intro m ⟨wire,hits,miss,access⟩
      let flag : Fin 18 → Fin 52 := fun i => (#[49, 46, 43, 37, 35, 31, 30, 27, 20, 18, 16, 15, 14, 17, 28, 11, 5, 29] : Array (Fin 52))[i.val]!
      exact packing positive pivot mask wire flag hits miss access (by decide)
