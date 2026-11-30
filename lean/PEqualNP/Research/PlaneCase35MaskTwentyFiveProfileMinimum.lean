import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35MaskTwentyFiveProfileMinimum :
    let raw : List Nat := [0x2,
      0x4,
      0x8,
      0x10,
      0x20,
      0x40,
      0x80,
      0x400,
      0x1000,
      0x2000,
      0x4000,
      0x8000,
      0x20000,
      0x40000,
      0x80000,
      0x100000,
      0x200000,
      0x400000,
      0x800000,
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
      0x2000001000000,
      0x4000003000000,
      0x8000003000000,
      0x42030900504002000000020000000000000000000000000004040001420000002000000000000000000000000000000000000000000000100000b000000,
      0x42074900504002000000d602000000000000000000000000040400014200000160490000000000000000000000000000000000000000001000003000000,
      0x4000878003c00001000000000003e000e4080000003c01fff00000007ffc0000001ff902290000000000100000b000000,
      0x273001e200007fe0f800040000ffc1f000003ffc03800000000ffffff81f82000000000000,
      0x273001e200007fe0f800040000ffc1f000003ffc03800000000ffffff81f84000000000000,
      0x3fffff2103a48272010a71fe2800004a005e0abe028000000911001700021600c028042f82b9f2aebf80f84000000000000,
      0x3fffff2103a48272010a71fe2800004a005e0abe028000000911001700021600c028042f82b9f2aebf80f88000000000000,
      0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a3080000068880d000002000000,
      0x281ee0207b803e6000fff1fe0273020c00e100f80c002041e38ffc1f007801cf00001ffc01001fc1fe0180f000000000000,
      0x4480987a177d15a01bf4092282203e000e40ce800003c01fff2781d007ffd2e80381ff902295bfbfc80d81000000000000,
      0x4480987a177d15a01bf4092282203e000e40ce800003c01fff2781d007ffd2e80381ff902295bfbfc80d82000000000000,
      0x4480987a177d15a01bf4092282203e000e40ce800003c01fff2781d007ffd2e80381ff902295bfbfc80d84000000000000,
      0x4480987a177d15a01bf4092282203e000e40ce800003c01fff2781d007ffd2e80381ff902295bfbfc80d88000000000000,
      0xfc03f000000000200000041072f00003fffff2103a48272010a71fe2800004a005e0abe028000000911001700021600c028042f82b9f2aebf80f83000000000000,
      0x1fe3adff87ffc3ff5f0034fe3f8f65e2f917680214043ede1ff001bf0f87fc00d87be005a3fb00000688f90000000000000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 41 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 41 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0x1,
      0x2]
  let hits := fun (rows : Finset (Fin 2)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have residualLower : ∀ rows : Finset (Fin 2), hits rows masks → 2 ≤ rows.card := by
    let search : Nat → List Nat → Bool := Nat.rec (fun ms => ms.isEmpty)
        (fun _ next ms => match ms with
          | [] => true
          | m :: _ => (List.range 2).any (fun r =>
              m.testBit r && next (ms.filter fun t => !t.testBit r)))
    have complete (k : Nat) (rows : Finset (Fin 2)) (ms : List Nat)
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
    have exhausted : search 1 masks = false := by decide +kernel
    intro rows covers
    by_contra small
    have := complete 1 rows masks (by omega) covers
    simp [exhausted] at this
  constructor
  · refine ⟨{1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 176}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x273001e200007fe0f800040000ffc1f000003ffc03800000000ffffff81f82000000000000 : Nat) >>> (1*r.val)) % 2 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
    let pairs : List (Nat × Nat) := [(0x4000003000000, 0x1),
      (0x273001e200007fe0f800040000ffc1f000003ffc03800000000ffffff81f82000000000000, 0x2)]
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
    have size : forced.card = 39 := by decide +kernel
    omega
