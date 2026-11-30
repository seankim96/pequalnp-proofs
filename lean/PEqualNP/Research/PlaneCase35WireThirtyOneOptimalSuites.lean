import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35WireThirtyOneOptimalSuites :
    let raw : List Nat := [0x10,
      0x40,
      0x80,
      0x400,
      0x800,
      0x2000,
      0x4000,
      0x8000,
      0x20000,
      0x40000,
      0x800000,
      0x40000000,
      0x80000000,
      0x100000000,
      0x200000000,
      0x800000000,
      0x1000000000,
      0x4000000000,
      0x8000000000,
      0x10000000000,
      0x20000000000,
      0x40000000000,
      0x80000000000,
      0x100000000000,
      0x400000000000,
      0x800000000000,
      0x1000000000000,
      0x4000000000000,
      0x8000000000000,
      0x300000c,
      0x3fc0fe000007bc0fe31f0e78000030c00000bb83fdc0660f00003e180000000000000000002c4e01b0000707877c000039e00000fb0000000079000000100000c,
      0x3fc0fe000007bc0fe31f0e78000030dfe3adff87ffc3ff5f0034fe3f8f65e2f917680214043ede1ff001bf0f87fc00d87be005a3fb00000688f9000000000000c,
      0x4603ce0888804638c1f00fe07ff00f0281ee0207b803e6000fff1fe0273031e20f1c7fe0f802041e38ffc1f007f03ffc0381fff81f8ffffff81f8000000000000c,
      0xffffffe8808040b8c1f00453fff00f03fffff2103a48272010a71fe2a73005e205e0ffe0f800040091ffc1f000217ffc038042f82b9ffffff81f8000000000000c,
      0xf93c04488f8047f8c1f00ffffff00f03fffffffffffc805ff108025527303fe20fffffe0f803c41fffffc1f007fffffc0381fffffffffffff81f8000000000000c,
      0xffffffe88f804138c1f000847ff00f03ffffffffffffffffffffffffa7303fe20fffffe0f803c40402ffc1f007fffffc038104018c2ffffff81f8000000000000c,
      0xffffffe88f8047f8c1f00ffffff00f011e300ffc403ffffffc03e00027303fe20fffffe0f803c41fffffc1f007fffffc0381fffffffffffff81f8000000000000c,
      0xffffffe88f8047f8c1f00ffffff00f03ffffffffffffffffffffffffa73009e200127fe0f803c41fffffc1f004083ffc03801846104ffffff81f8000000000000c]
    let forced : Finset (Fin 520) := {4, 6, 7, 10, 11, 13, 14, 15, 17, 18, 23, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51}
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    forced.card = 29 ∧ (2 : Fin 520) ∉ forced ∧ (3 : Fin 520) ∉ forced ∧
      ∀ rows : Finset (Fin 520), (rows.card ≤ 30 ∧ covers rows) ↔
        rows = insert 2 forced ∨ rows = insert 3 forced := by
  intro raw forced covers
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro rows
  constructor
  · rintro ⟨small, cover⟩
    have singletons : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (singletons r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let a : Nat := 0x300000c
    let b : Nat := 0x3fc0fe000007bc0fe31f0e78000030dfe3adff87ffc3ff5f0034fe3f8f65e2f917680214043ede1ff001bf0f87fc00d87be005a3fb00000688f9000000000000c
    have ma : a ∈ raw := by decide +kernel
    have mb : b ∈ raw := by decide +kernel
    have off : ∀ t ∈ forced, Nat.testBit a t.val = false ∧ Nat.testBit b t.val = false := by decide +kernel
    obtain ⟨r, hr, ra⟩ := cover a ma
    have hrf : r ∉ forced := fun h => Bool.noConfusion ((off r h).1.symm.trans ra)
    have fixedSize : forced.card = 29 := by decide +kernel
    have size : (insert r forced).card = 30 := by rw [Finset.card_insert_of_notMem hrf, fixedSize]
    have eq : insert r forced = rows :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hr sub) (small.trans_eq size.symm)
    obtain ⟨s, hs, sb⟩ := cover b mb
    rw [← eq, Finset.mem_insert] at hs
    rcases hs with same | old
    · subst s
      have both : Nat.testBit (a &&& b) r.val = true := by simp [Nat.testBit_and, ra, sb]
      have simple : a &&& b = 2 ^ 2 ||| 2 ^ 3 := by decide +kernel
      rw [simple, Nat.testBit_or, Bool.or_eq_true] at both
      simp only [Nat.testBit_two_pow, decide_eq_true_eq] at both
      rcases both with left | right
      · have num : r = 2 := Fin.ext (by omega)
        exact Or.inl (num ▸ eq.symm)
      · have num : r = 3 := Fin.ext (by omega)
        exact Or.inr (num ▸ eq.symm)
    · exact Bool.noConfusion ((off s old).2.symm.trans sb)
  · rintro (rfl | rfl) <;> decide +kernel
