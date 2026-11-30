import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35FourWireMinimumTests :
    let raw : List Nat := [0x1,
      0x2,
      0x4,
      0x8,
      0x10,
      0x20,
      0x40,
      0x80,
      0x100,
      0x200,
      0x400,
      0x800,
      0x1000,
      0x2000,
      0x4000,
      0x8000,
      0x10000,
      0x20000,
      0x40000,
      0x80000,
      0x100000,
      0x200000,
      0x400000,
      0x800000,
      0x4000000,
      0x10000000,
      0x20000000,
      0x40000000,
      0x80000000,
      0x100000000,
      0x200000000,
      0x400000000,
      0x800000000,
      0x1000000000,
      0x2000000000,
      0x4000000000,
      0x8000000000,
      0x10000000000,
      0x20000000000,
      0x40000000000,
      0x80000000000,
      0x100000000000,
      0x200000000000,
      0x400000000000,
      0x800000000000,
      0x1000000000000,
      0x2000000000000,
      0x4000000000000,
      0x8000000000000,
      0x80007c000000e028000000000000000000000000000000000003e000e4080000003c01fff00000007ffc0000001ff902290000000000000000b000000,
      0x80005c000800e02a380000000000000000000000000000002002e000e408e800001c01fc7078000078fd0e00001ff802011a01f800000000000000000]
    let fixed : Finset (Fin 520) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51}
    let extra : Finset (Fin 520) := {92, 101, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 150, 151, 152, 153, 154, 155, 159, 160, 161, 162, 192, 193, 194, 198, 199, 200, 201, 202, 203, 204, 214, 215, 216, 247, 254, 257, 258, 259, 273, 274, 275, 277, 423, 425, 433, 434, 435, 462, 463, 464, 466, 483}
    let covers := fun (S : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ S, Nat.testBit m r.val = true
    fixed.card = 49 ∧ extra.card = 54 ∧ (∀ r ∈ extra, 52 ≤ r.val) ∧
      (∀ S, covers S → 50 ≤ S.card) ∧
      (∀ S : Finset (Fin 520), (covers S ∧ S.card = 50) ↔ ∃ r ∈ extra, S = insert r fixed) := by
  intro raw fixed extra covers
  let a : Nat := 0x80007c000000e028000000000000000000000000000000000003e000e4080000003c01fff00000007ffc0000001ff902290000000000000000b000000
  let b : Nat := 0x80005c000800e02a380000000000000000000000000000002002e000e408e800001c01fc7078000078fd0e00001ff802011a01f800000000000000000
  have size : fixed.card = 49 := by decide +kernel
  have classes : ∀ m ∈ raw, m = a ∨ m = b ∨ ∃ r ∈ fixed, Nat.testBit m r.val = true := by decide +kernel
  have mem : a ∈ raw ∧ b ∈ raw := by decide +kernel
  have off : ∀ r ∈ fixed, Nat.testBit a r.val = false ∧ Nat.testBit b r.val = false := by decide +kernel
  have ix : ∀ r : Fin 520, r ∈ extra ↔ Nat.testBit a r.val = true ∧ Nat.testBit b r.val = true := by decide +kernel
  have singles : ∀ r ∈ fixed, 2 ^ r.val ∈ raw := by decide +kernel
  have sub (S) (ok : covers S) : fixed ⊆ S := by
    intro r hr
    obtain ⟨t, ht, h⟩ := ok _ (singles r hr)
    have eq : r = t := Fin.ext (by simpa [Nat.testBit_two_pow] using h)
    exact eq.symm ▸ ht
  have ex (S) (ok : covers S) : ∃ r ∈ S, r ∉ fixed ∧ Nat.testBit a r.val = true := by
    obtain ⟨r, hr, ha⟩ := ok _ mem.1
    exact ⟨r, hr, fun hf => Bool.noConfusion ((off r hf).1.symm.trans ha), ha⟩
  refine ⟨size, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro S ok
    obtain ⟨r, hr, hf, _⟩ := ex S ok
    have le := Finset.card_le_card (Finset.insert_subset hr (sub S ok))
    rw [Finset.card_insert_of_notMem hf, size] at le
    exact le
  · intro S
    constructor
    · rintro ⟨ok, hs⟩
      obtain ⟨r, hr, hf, ha⟩ := ex S ok
      have eq : insert r fixed = S := Finset.eq_of_subset_of_card_le (Finset.insert_subset hr (sub S ok)) (by
        rw [Finset.card_insert_of_notMem hf, size, hs])
      obtain ⟨t, ht, hb⟩ := ok _ mem.2
      rw [← eq, Finset.mem_insert] at ht
      have same : t = r := ht.resolve_right (fun h => Bool.noConfusion ((off t h).2.symm.trans hb))
      exact ⟨r, (ix r).2 ⟨ha, same ▸ hb⟩, eq.symm⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨ha, hb⟩ := (ix r).1 hr
      have hf : r ∉ fixed := fun h => Bool.noConfusion ((off r h).1.symm.trans ha)
      constructor
      · intro m hm
        rcases classes m hm with eq | eq | ⟨t, ht, bit⟩
        · exact ⟨r, Finset.mem_insert_self _ _, eq.symm ▸ ha⟩
        · exact ⟨r, Finset.mem_insert_self _ _, eq.symm ▸ hb⟩
        · exact ⟨t, Finset.mem_insert_of_mem ht, bit⟩
      · rw [Finset.card_insert_of_notMem hf, size]
