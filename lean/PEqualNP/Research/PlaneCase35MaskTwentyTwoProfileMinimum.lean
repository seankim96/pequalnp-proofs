import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35MaskTwentyTwoProfileMinimum :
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
      0x1003000000,
      0x2003000000,
      0x4003000000,
      0x8003000000,
      0x440380008880000000c00e003380000001c000000003c0000ffc0000000020c00e000f80000000000000000007801cf00001ff800001e01f800000001000000000,
      0x1e3ad000002c3fb510034c2200001e2f9176802140400000000000000038400d84a0005a30800000688800008002000000,
      0x3fc0fe0000000000031f0e78000030c00000000001c0660f00003e1800000000000000000000000000000000077c000039e00000fb0000000079000f001000000,
      0x8080000001f000007ff00f00000000000000000000000000000001e200007fe0f80000000000000000003ffc03800000000ffffff81f80001000000000,
      0x8080000001f000007ff00f00000000000000000000000000000001e200007fe0f80000000000000000003ffc03800000000ffffff81f80002000000000,
      0x8080000001f000007ff00f00000000000000000000000000000001e200007fe0f80000000000000000003ffc03800000000ffffff81f80004000000000,
      0x8080000001f000007ff00f00000000000000000000000000000001e200007fe0f80000000000000000003ffc03800000000ffffff81f80008000000000,
      0x1e3ad000003c3ff5f0034fe380001e2f917680214040000000000000007fc00d87be005a3fb00000688f90008000000000,
      0x3fc0fe0000000000031f0e78000030c00000000003c3ff5f0034fe380000000000000000000000000000000007fc00d87be005a3fb00000688f9000f000000000,
      0x8901200800000000a00e02ab80000004809000003d15a01bf4092280003e000e40ce80000000000000000007ffd2e80381ff902295bfbfc80d80001000000000,
      0x8901200800000000a00e02ab80000004809000003d15a01bf4092280003e000e40ce80000000000000000007ffd2e80381ff902295bfbfc80d80004000000000,
      0x8901200800000000a00e02ab80000004809000003d15a01bf4092280003e000e40ce80000000000000000007ffd2e80381ff902295bfbfc80d80008000000000,
      0xffffffe00000000000000453f2f001001ffff0000008272010a71fe2800004a005e0abe028000000000000000021600c028042f82b9f2aebf80f80001000000000,
      0xffffffe00000000000000453f2f001001ffff0000008272010a71fe2800004a005e0abe028000000000000000021600c028042f82b9f2aebf80f80004000000000,
      0xffffffe00000000000000453f2f001001ffff0000008272010a71fe2800004a005e0abe028000000000000000021600c028042f82b9f2aebf80f80008000000000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 48 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 48 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0x6,
      0x9,
      0x11,
      0x1a,
      0x1c]
  let hits := fun (rows : Finset (Fin 5)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have residualLower : ∀ rows : Finset (Fin 5), hits rows masks → 3 ≤ rows.card := by
    let search : Nat → List Nat → Bool := Nat.rec (fun ms => ms.isEmpty)
        (fun _ next ms => match ms with
          | [] => true
          | m :: _ => (List.range 5).any (fun r =>
              m.testBit r && next (ms.filter fun t => !t.testBit r)))
    have complete (k : Nat) (rows : Finset (Fin 5)) (ms : List Nat)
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
  · refine ⟨{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 139}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x4004924924920024924800040020040000000000000000000000249b00124924824804929249249200000049b00024000000124000000000000000000000000190924012006000024c2492492400000092600012000000000000080024a00200002480000000924924a000051240000000000000000000000000000000000000000000000004926404931249249290000001b8012492492492000000002498094924924924924925228000028db601000000000859000000003000000000000000000 : Nat) >>> (3*r.val)) % 8 % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)
    let pairs : List (Nat × Nat) := [(0x440380008880000000c00e003380000001c000000003c0000ffc0000000020c00e000f80000000000000000007801cf00001ff800001e01f800000001000000000, 0x6),
      (0x2003000000, 0x9),
      (0x1e3ad000002c3fb510034c2200001e2f9176802140400000000000000038400d84a0005a30800000688800008002000000, 0x11),
      (0x3fc0fe0000000000031f0e78000030c00000000001c0660f00003e1800000000000000000000000000000000077c000039e00000fb0000000079000f001000000, 0x1a),
      (0x8080000001f000007ff00f00000000000000000000000000000001e200007fe0f80000000000000000003ffc03800000000ffffff81f80002000000000, 0x1c)]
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
