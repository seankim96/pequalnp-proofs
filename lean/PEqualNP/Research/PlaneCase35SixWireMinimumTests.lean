import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35SixWireMinimumTests :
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
      0x13500b2800100a800000000080000000000000000000000000180a8000800000000200000000000000000000000000000000000000000000000000000000,
      0x80007c000000e028000000000000000000000000000000000003e000e4080000003c01fff00000007ffc0000001ff902290000000000000000b000000,
      0x80005c000800e02a380000000000000000000000000000002002e000e408e800001c01fc7078000078fd0e00001ff802011a01f800000000000000000,
      0x1fe3adff87ffc3ff5f0034fe3f8f65e2f917680214043ede1ff001bf0f87fc00d87be005a3fb00000688f90000000000000]
    let fixed : Finset (Fin 520) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51}
    let left : Finset (Fin 520) := {225, 263, 279, 281, 283, 291, 292, 399, 439, 441, 443, 452, 467, 469, 472, 473, 475, 484, 486, 488, 489, 492}
    let right : Finset (Fin 520) := {92, 101, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 150, 151, 152, 153, 154, 155, 159, 160, 161, 162, 192, 193, 194, 198, 199, 200, 201, 202, 203, 204, 214, 215, 216, 247, 254, 257, 258, 259, 273, 274, 275, 277, 423, 425, 433, 434, 435, 462, 463, 464, 466, 483}
    let marked : Finset (Fin 520) := {52, 55, 56, 57, 58, 59, 63, 67, 69, 70, 92, 93, 95, 96, 97, 98, 99, 100, 101, 105, 107, 108, 110, 121, 122, 123, 124, 125, 127, 128, 129, 130, 135, 136, 138, 139, 150, 151, 152, 153, 154, 155, 156, 157, 158, 163, 164, 165, 166, 167, 172, 173, 174, 175, 176, 177, 179, 180, 192, 193, 194, 195, 196, 197, 198, 199, 200, 205, 206, 207, 208, 210, 211, 213, 214, 215, 216, 217, 222, 230, 232, 237, 247, 249, 250, 252, 253, 254, 256, 260, 263, 264, 265, 266, 267, 269, 273, 274, 275, 276, 278, 281, 282, 284, 285, 286, 287, 291, 292, 293, 294, 295, 296, 297, 301, 302, 303, 304, 305, 306, 307, 310, 312, 313, 324, 325, 326, 327, 328, 330, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 374, 375, 377, 379, 380, 381, 385, 386, 387, 388, 389, 390, 391, 392}
    let covers := fun (S : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ S, Nat.testBit m r.val = true
    fixed.card = 49 ∧ left.card = 22 ∧ right.card = 54 ∧
      (left ∩ marked).card = 4 ∧ (right ∩ marked).card = 22 ∧
      (∃ S, covers S ∧ S.card = 51) ∧ (∀ S, covers S → 51 ≤ S.card) ∧
      (∀ S, (covers S ∧ S.card = 51) ↔
        ∃ x ∈ left, ∃ y ∈ right, (x ∈ marked ∨ y ∈ marked) ∧ S = insert x (insert y fixed)) := by
  intro raw fixed left right marked covers
  let a : Nat := 0x13500b2800100a800000000080000000000000000000000000180a8000800000000200000000000000000000000000000000000000000000000000000000
  let b : Nat := 0x80007c000000e028000000000000000000000000000000000003e000e4080000003c01fff00000007ffc0000001ff902290000000000000000b000000
  let c : Nat := 0x80005c000800e02a380000000000000000000000000000002002e000e408e800001c01fc7078000078fd0e00001ff802011a01f800000000000000000
  let d : Nat := 0x1fe3adff87ffc3ff5f0034fe3f8f65e2f917680214043ede1ff001bf0f87fc00d87be005a3fb00000688f90000000000000
  have card : fixed.card = 49 := by decide +kernel
  have mem : a ∈ raw ∧ b ∈ raw ∧ c ∈ raw ∧ d ∈ raw := by decide +kernel
  have singles : ∀ r ∈ fixed, 2 ^ r.val ∈ raw := by decide +kernel
  have src (S) (ok : covers S) : fixed ⊆ S := by
    intro r hr
    obtain ⟨s, hs, bit⟩ := ok _ (singles r hr)
    have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
    exact eq.symm ▸ hs
  have force : ∀ r : Fin 520, Nat.testBit a r.val = true ↔ r ∈ left := by decide +kernel
  have off : ∀ r ∈ fixed, ∀ m ∈ [a,b,c,d], Nat.testBit m r.val = false := by decide +kernel
  have split : ∀ r ∈ left, r ∉ fixed ∧ Nat.testBit b r.val = false ∧ Nat.testBit c r.val = false := by decide +kernel
  have rightOK : ∀ r : Fin 520, r ∈ right ↔ Nat.testBit b r.val = true ∧ Nat.testBit c r.val = true := by decide +kernel
  have markedOK : ∀ r : Fin 520, r ∈ marked ↔ Nat.testBit d r.val = true := by decide +kernel
  have simple : ∀ m ∈ raw, m ∈ [a,b,c,d] ∨ ∃ r ∈ fixed, Nat.testBit m r.val = true := by decide +kernel
  have collect (S) (ok : covers S) : ∃ x ∈ left, ∃ y : Fin 520,
      insert x (insert y fixed) ⊆ S ∧ (insert x (insert y fixed)).card = 51 ∧
      Nat.testBit b y.val = true := by
    obtain ⟨x, hx, ax⟩ := ok _ mem.1
    obtain ⟨y, hy, by'⟩ := ok _ mem.2.1
    have xl := (force x).mp ax
    have yf : y ∉ fixed := fun h => Bool.noConfusion ((off y h b (by simp)).symm.trans by')
    have xy : x ≠ y := fun h => Bool.noConfusion (((split x xl).2.1).symm.trans (h.symm ▸ by'))
    refine ⟨x,xl,y,Finset.insert_subset hx (Finset.insert_subset hy (src S ok)), ?_, by'⟩
    rw [Finset.card_insert_of_notMem (by simpa using And.intro xy (split x xl).1),
        Finset.card_insert_of_notMem yf, card]
  refine ⟨card, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · exact ⟨insert 225 (insert 92 fixed), by decide +kernel⟩
  · intro S ok
    obtain ⟨x, _, y, sub, size, _⟩ := collect S ok
    exact size ▸ Finset.card_le_card sub
  · intro S
    constructor
    · rintro ⟨ok, size⟩
      obtain ⟨x, hx, y, sub, n, by'⟩ := collect S ok
      have eq := Finset.eq_of_subset_of_card_le sub (size.trans n.symm).le
      have candidates (m : Nat) (hm : m ∈ [a,b,c,d]) (hr : m ∈ raw) :
          Nat.testBit m x.val = true ∨ Nat.testBit m y.val = true := by
        obtain ⟨t, ht, bit⟩ := ok m hr
        rw [← eq, Finset.mem_insert, Finset.mem_insert] at ht
        rcases ht with h | h | h
        · exact Or.inl (h ▸ bit)
        · exact Or.inr (h ▸ bit)
        · exact Bool.noConfusion ((off t h m hm).symm.trans bit)
      have cy := (candidates c (by simp) mem.2.2.1).resolve_left
        (fun h => Bool.noConfusion ((split x hx).2.2.symm.trans h))
      exact ⟨x,hx,y,(rightOK y).2 ⟨by',cy⟩,
        (candidates d (by simp) mem.2.2.2).imp ((markedOK x).2) ((markedOK y).2), eq.symm⟩
    · rintro ⟨x,hx,y,hy,hmark,rfl⟩
      have by' := ((rightOK y).1 hy).1
      have yf : y ∉ fixed := fun h => Bool.noConfusion ((off y h b (by simp)).symm.trans by')
      have xy : x ≠ y := fun h => Bool.noConfusion ((split x hx).2.1.symm.trans (h.symm ▸ by'))
      constructor
      · intro m hm
        rcases simple m hm with h | ⟨t,ht,bit⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl
          · exact ⟨x, by simp, (force x).2 hx⟩
          · exact ⟨y, by simp, by'⟩
          · exact ⟨y, by simp, ((rightOK y).1 hy).2⟩
          · rcases hmark with h | h
            · exact ⟨x, by simp, (markedOK x).1 h⟩
            · exact ⟨y, by simp, (markedOK y).1 h⟩
        · exact ⟨t, by simp [ht], bit⟩
      · rw [Finset.card_insert_of_notMem (by simpa using And.intro xy (split x hx).1),
            Finset.card_insert_of_notMem yf, card]
