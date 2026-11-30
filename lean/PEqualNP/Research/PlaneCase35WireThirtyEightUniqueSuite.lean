import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35WireThirtyEightUniqueSuite :
    let raw : List Nat := [0x40,
      0x80,
      0x2000,
      0x200000,
      0x10000000,
      0x40000000,
      0x80000000,
      0x100000000,
      0x200000000,
      0x800000000,
      0x1000000000,
      0x40000000000,
      0x80000000000,
      0x400000000000,
      0x800000000000,
      0x1fe70007fff383c00000000000000003f3c7f9e0000000fe3e1986791000003000000,
      0x73fc00000007f80fffc0000003fc1fff80000000000000000001fff801ff1000003000000,
      0x1ff90007fdbde9800000000000000000000000000000000000000000000000000000000000037efb7e400000007bf336ab901000003000000,
      0x3fce0000007ff7357400000000000000000000000000000000000000000000000000fb7ff38800000000000000000e6ceef988a1000003000000,
      0x1db0b0d83dc5502000543021000000000000000000000000006d5001f62000316208001c2000d8442000002d1408000000000a4040100001000003000000,
      0x80000080007c000000e028000000004000878003c00001000000000003e000e4080000003c01fff00000007ffc0000001ff9022900000000001000003000000,
      0x440e0000008e09180b4f0cf00809c0000021119303c2dc1e102e080180120000c7c123092427398f840800c38060184610401c1e679861000003000000,
      0x1f00007ffffe00000000000003e0000fffffc00000000000007fffc000000000000003fffffffffffff80000000000000000000000000001000003000000,
      0x7c00010f000780001fff0000000000000000f80003fffe00000000078003ffff00000000003ffe00000000007fffffffffe000000000000000001000003000000,
      0x11100440202490048c006053002421640105210124908042a108025500000090600023522db410a00092646b69058810481a93254b7840cc9546f1000003000000,
      0x200270040070002700000000707ff001103004444002381c0c03e00040c0003c01e0007f00003811c0c03e0000003c0ffc01e07fe00fe0007fe001000003000000,
      0xdddd8060fd86800000c67e1b838000740fc1f000003dc1e331cc000600002ec1f602838001c40000000000000589c05000221b800050000e800021000003000000,
      0xe82fb1af0bd105eb32000604b080d00b76d0107ec340000c5c34200083c1c0000ee18c8d00080016c34082001000000000016480a001a001002001000003000000,
      0xf800001fffff80000000000000000003fffff00000000000000000007ffffffffffffffffffc000000000000000000000000000000000000000001000003000000,
      0xffffffe0000000000000000000000003ffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000001000003000000,
      0x890128888047f8c1f00e02fff00f004480987a177d15a01bf40922a7303fe20e40ffe0f803c41fffffc1f007fffffc0381ff90229ffffff81f81000000000000,
      0xf93c04488f8047f8c1f00ffffff00f03fffffffffffc805ff108025527303fe20fffffe0f803c41fffffc1f007fffffc0381fffffffffffff81f81000000000000,
      0xffffffe88f804138c1f000847ff00f03ffffffffffffffffffffffffa7303fe20fffffe0f803c40402ffc1f007fffffc038104018c2ffffff81f81000000000000,
      0xffffffe88f8047f8c1f00ffffff00f011e300ffc403ffffffc03e00027303fe20fffffe0f803c41fffffc1f007fffffc0381fffffffffffff81f81000000000000,
      0xffffffe88f8047f8c1f00ffffff00f03ffffffffffffffffffffffffa73009e200127fe0f803c41fffffc1f004083ffc03801846104ffffff81f81000000000000]
    let forced : Finset (Fin 520) := {6, 7, 13, 21, 28, 30, 31, 32, 33, 35, 36, 42, 43, 46, 47}
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (insert 48 forced).card = 16 ∧
      ∀ rows : Finset (Fin 520), (rows.card ≤ 16 ∧ covers rows) ↔ rows = insert 48 forced := by
  intro raw forced covers
  constructor
  · decide +kernel
  intro rows
  constructor
  · rintro ⟨small, cover⟩
    have singletons : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (singletons r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let a : Nat := 0x1fe70007fff383c00000000000000003f3c7f9e0000000fe3e1986791000003000000
    let b : Nat := 0x80000080007c000000e028000000004000878003c00001000000000003e000e4080000003c01fff00000007ffc0000001ff9022900000000001000003000000
    let c : Nat := 0x890128888047f8c1f00e02fff00f004480987a177d15a01bf40922a7303fe20e40ffe0f803c41fffffc1f007fffffc0381ff90229ffffff81f81000000000000
    have ma : a ∈ raw := by decide +kernel
    have mb : b ∈ raw := by decide +kernel
    have mc : c ∈ raw := by decide +kernel
    have off : ∀ t ∈ forced, a.testBit t.val = false ∧ b.testBit t.val = false ∧ c.testBit t.val = false := by decide +kernel
    obtain ⟨r, hr, ra⟩ := cover a ma
    have hrf : r ∉ forced := fun h => Bool.noConfusion ((off r h).1.symm.trans ra)
    have fixedSize : forced.card = 15 := by decide +kernel
    have size : (insert r forced).card = 16 := by rw [Finset.card_insert_of_notMem hrf, fixedSize]
    have eq : insert r forced = rows :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hr sub) (small.trans_eq size.symm)
    have hit (m : Nat) (hm : m ∈ raw) (miss : ∀ t ∈ forced, m.testBit t.val = false) : m.testBit r.val = true := by
      obtain ⟨s, hs, sb⟩ := cover m hm
      rw [← eq, Finset.mem_insert] at hs
      rcases hs with same | old
      · exact same ▸ sb
      · exact Bool.noConfusion ((miss s old).symm.trans sb)
    have rb := hit b mb (fun t ht => (off t ht).2.1)
    have rc := hit c mc (fun t ht => (off t ht).2.2)
    have bit : ((a &&& b) &&& c).testBit r.val = true := by simp [Nat.testBit_and, ra, rb, rc]
    have only : (a &&& b) &&& c = 2 ^ 48 := by decide +kernel
    rw [only, Nat.testBit_two_pow] at bit
    have loc : r = 48 := Fin.ext (by change r.val = 48; exact (of_decide_eq_true bit).symm)
    exact loc ▸ eq.symm
  · rintro rfl
    decide +kernel
