import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35MaskTwentyThreeProfileMinimum :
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
      0x100000000000,
      0x200000000000,
      0x400000000000,
      0x800000000000,
      0x1000000000000,
      0x2000000000000,
      0x4000000000000,
      0x8000000000000,
      0x10003000000,
      0x20003000000,
      0x30002000000,
      0x40003000000,
      0x80003000000,
      0x40380000000042800c00e0033800000000000078003c0000ffc000000000000000000000000001e00c7c00007801cf00001ff800001e01f800000010000000000,
      0x40380000000042800c00e0033800000000000078003c0000ffc000000000000000000000000001e00c7c00007801cf00001ff800001e01f800000040000000000,
      0x40380000000042800c00e0033800000000000078003c0000ffc000000000000000000000000001e00c7c00007801cf00001ff800001e01f800000080000000000,
      0x4038c1f000007ff00f0000000000000000000000000000000000000000000000040000ffc1f000003ffc03800000000ffffff81f80010000000000,
      0x4038c1f000007ff00f0000000000000000000000000000000000000000000000040000ffc1f000003ffc03800000000ffffff81f80040000000000,
      0x4038c1f000007ff00f0000000000000000000000000000000000000000000000040000ffc1f000003ffc03800000000ffffff81f80080000000000,
      0x7ffffe0000000a080000453f2f00100000002103a48272010a71fe2800000000000000000000000911001700021600c028042f82b9f2aebf80f80040000000000,
      0x7ffffe0000000a080000453f2f00100000002103a48272010a71fe2800000000000000000000000911001700021600c028042f82b9f2aebf80f80080000000000,
      0xff87ffc3ff5f0034fe380000000000000000003ede1ff001bf0f87fc00d87be005a3fb00000688f90010000000000,
      0x3fc0fe000007bc0fe31f0e78000030c00000bb83fdc0660f00003e180000000000000000002c4e01b0000707877c000039e00000fb000000007900d0001000000,
      0x6f5851fa8bac0d000e8000000000000000000000000000000000000000000003ffff6eefec8d27de9ff2d949bd07d460d514075040020002000000,
      0x890120000007c000a00e02ab8000000000087a177d15a01bf4092280000000000000000003c01fff2781d007ffd2e80381ff902295bfbfc80d80010000000000,
      0x890120000007c000a00e02ab8000000000087a177d15a01bf4092280000000000000000003c01fff2781d007ffd2e80381ff902295bfbfc80d80040000000000,
      0x890120000007c000a00e02ab8000000000087a177d15a01bf4092280000000000000000003c01fff2781d007ffd2e80381ff902295bfbfc80d80080000000000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 48 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 48 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0x1,
      0x2,
      0x4]
  let hits := fun (rows : Finset (Fin 3)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have residualLower : ∀ rows : Finset (Fin 3), hits rows masks → 3 ≤ rows.card := by
    let search : Nat → List Nat → Bool := Nat.rec (fun ms => ms.isEmpty)
        (fun _ next ms => match ms with
          | [] => true
          | m :: _ => (List.range 3).any (fun r =>
              m.testBit r && next (ms.filter fun t => !t.testBit r)))
    have complete (k : Nat) (rows : Finset (Fin 3)) (ms : List Nat)
        (budget : rows.card ≤ k) (covers : hits rows ms) : search k ms = true := by
      induction k generalizing rows ms with
      | zero =>
        have empty : rows = ∅ := Finset.card_eq_zero.mp (by omega)
        cases ms with
        | nil => rfl
        | cons m tail =>
          obtain ⟨r, hr, _⟩ := covers m (by simp)
          simp [empty] at hr
      | succ k ih =>
        cases ms with
        | nil => rfl
        | cons m tail =>
          obtain ⟨r, hr, on⟩ := covers m (by simp)
          apply List.any_eq_true.mpr
          refine ⟨r.val, List.mem_range.mpr r.isLt, ?_⟩
          simp only [on, Bool.true_and]
          apply ih (rows.erase r)
          · rw [Finset.card_erase_of_mem hr]
            omega
          · intro t ht
            obtain ⟨mem, off⟩ := List.mem_filter.mp ht
            obtain ⟨s, hs, yes⟩ := covers t mem
            refine ⟨s, Finset.mem_erase.mpr ⟨?_, hs⟩, yes⟩
            intro eq
            subst s
            simp [yes] at off
    have exhausted : search 2 masks = false := by decide +kernel
    intro rows covers
    by_contra small
    have := complete 2 rows masks (by omega) covers
    simp [exhausted] at this
  constructor
  · refine ⟨{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 44, 45, 46, 47, 48, 49, 50, 51, 371, 421}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 44, 45, 46, 47, 48, 49, 50, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x100005400000000000000000100440000050000054000005054000000000000000000000aaaa956aaaaaa55aaaaa22aa55555a20aaa80a800000000000000000000000000000000000000aa8a2a956aaaa5015528aaa00aa956aaaa15055a2802a8aa9555562880aaa8a0154000155688080aa8200001200000000000000000000 : Nat) >>> (2*r.val)) % 4 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
    let pairs : List (Nat × Nat) := [(0x20003000000, 0x1),
      (0x40380000000042800c00e0033800000000000078003c0000ffc000000000000000000000000001e00c7c00007801cf00001ff800001e01f800000040000000000, 0x2),
      (0xff87ffc3ff5f0034fe380000000000000000003ede1ff001bf0f87fc00d87be005a3fb00000688f90010000000000, 0x4)]
    have source : ∀ m ∈ masks, ∃ p ∈ pairs, p.2 = m ∧ p.1 ∈ raw := by decide +kernel
    have translate : ∀ p ∈ pairs, ∀ r : Fin 520, Nat.testBit p.1 r.val = true →
        r ∉ forced ∧ Nat.testBit p.2 (assign r).val = true := by decide +kernel
    have lower := residualLower ((rows \ forced).image assign) (by
      intro m hm
      obtain ⟨p, hp, rfl, hraw⟩ := source m hm
      obtain ⟨r, hr, on⟩ := cover _ hraw
      obtain ⟨free, good⟩ := translate p hp r on
      exact ⟨assign r, Finset.mem_image_of_mem assign (Finset.mem_sdiff.mpr ⟨hr, free⟩), good⟩)
    have upper : ((rows \ forced).image assign).card ≤ (rows \ forced).card := Finset.card_image_le
    rw [Finset.card_sdiff_of_subset sub] at upper
    have size : forced.card = 45 := by decide +kernel
    omega
