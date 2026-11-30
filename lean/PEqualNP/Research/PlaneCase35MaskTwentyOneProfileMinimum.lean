import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35MaskTwentyOneProfileMinimum :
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
      0x103000000,
      0x203000000,
      0x403000000,
      0x803000000,
      0x1fe3ad0585840001510034c2200f640000176802140400001fd001b90800000000000005a30800000688800000102000000,
      0x1fe3ad0585840001510034c2200f640000176802140400001fd001b90800000000000005a30800000688800000202000000,
      0x1fe3ad0585840001510034c2200f640000176802140400001fd001b90800000000000005a30800000688800000402000000,
      0x1fe3ad0585840001510034c2200f640000176802140400001fd001b90800000000000005a30800000688800000802000000,
      0x3c0fe0000003c0fe0000e78000030c000000383fc00000f00003e18000000000000000000000001b00007078000000000000000fb00000000790000f01000000,
      0x800800038c00000007ff00f000000000000000000000000000730000000007fe0f800000000ffc1f00000000000000000000ffffff81f80000100000000,
      0x800800038c00000007ff00f000000000000000000000000000730000000007fe0f800000000ffc1f00000000000000000000ffffff81f80000200000000,
      0x800800038c00000007ff00f000000000000000000000000000730000000007fe0f800000000ffc1f00000000000000000000ffffff81f80000400000000,
      0x800800038c00000007ff00f000000000000000000000000000730000000007fe0f800000000ffc1f00000000000000000000ffffff81f80000800000000,
      0x400380080880043800000e007f80000201c00007800000000ffc0000070000000e007f800000001e00ffc000000000000001ff80000fffff800000000f00000000,
      0x1fe3ad0787fc00015f0034fe380f640000176802140400001ff001bf0f80000000000005a3fb00000688f90000100000000,
      0x1fe3ad0787fc00015f0034fe380f640000176802140400001ff001bf0f80000000000005a3fb00000688f90000200000000,
      0x1fe3ad0787fc00015f0034fe380f640000176802140400001ff001bf0f80000000000005a3fb00000688f90000400000000,
      0x1fe3ad0787fc00015f0034fe380f640000176802140400001ff001bf0f80000000000005a3fb00000688f90000800000000,
      0x3c0fe0000003c0fe0000e78000030c000000787fc00015f0034fe3800000000000000000000001ff001bf0f80000000000005a3fb00000688f90000f00000000,
      0x90120080007c000000e02ab8000004480907a174000001bf40922822000000e40ce800000001fff2781d0000000000001ff902295bfbfc80d80000100000000,
      0x90120080007c000000e02ab8000004480907a174000001bf40922822000000e40ce800000001fff2781d0000000000001ff902295bfbfc80d80000200000000,
      0x90120080007c000000e02ab8000004480907a174000001bf40922822000000e40ce800000001fff2781d0000000000001ff902295bfbfc80d80000800000000,
      0xf83fffe0000000a080000453f2f00103fffff0103a40000010a71fe28000000005e0abe0280000009110017000000000000042f82b9f2aebf80f80000100000000,
      0xf83fffe0000000a080000453f2f00103fffff0103a40000010a71fe28000000005e0abe0280000009110017000000000000042f82b9f2aebf80f80000200000000,
      0xf83fffe0000000a080000453f2f00103fffff0103a40000010a71fe28000000005e0abe0280000009110017000000000000042f82b9f2aebf80f80000400000000,
      0xf83fffe0000000a080000453f2f00103fffff0103a40000010a71fe28000000005e0abe0280000009110017000000000000042f82b9f2aebf80f80000800000000,
      0x4003ce080880042880000e4073f0010281ee0007b80000000fff1fe0030000000f002fe02800001e10d7c170000000000001fff80b8feafff80f80000f00000000,
      0x4003ce0808800638c0000fe07ff00f0281ee0007b80000000fff1fe0073000000e100f80c000001e38ffc1f0000000000001ffc01001fc1fe01800000f00000000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 48 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 48 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0xb,
      0x13,
      0x15,
      0x54,
      0x64,
      0x78,
      0x3e]
  let hits := fun (rows : Finset (Fin 7)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have residualLower : ∀ rows : Finset (Fin 7), hits rows masks → 3 ≤ rows.card := by
    let search : Nat → List Nat → Bool := Nat.rec (fun ms => ms.isEmpty)
        (fun _ next ms => match ms with
          | [] => true
          | m :: _ => (List.range 7).any (fun r =>
              m.testBit r && next (ms.filter fun t => !t.testBit r)))
    have complete (k : Nat) (rows : Finset (Fin 7)) (ms : List Nat)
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
  · refine ⟨{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 99, 421}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0xc000000925b600249248c00000600c000000000c9276c004892480000000006d82480493b6db6c920000004920002580000036c000000000000a4db60a44928000000000000000024a6db6db6c00000092500012001b60120000000000000000006d80000001b6db6c900004924000000000000000036d800240adb6db6d800024920000492000000000000000000000000000000036db6db600000000249409db6db6db6db6db6c924000024924010000000000006ec000001000000000000000000 : Nat) >>> (3*r.val)) % 8 % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7)
    let pairs : List (Nat × Nat) := [(0x403000000, 0xb),
      (0x103000000, 0x13),
      (0x1fe3ad0585840001510034c2200f640000176802140400001fd001b90800000000000005a30800000688800000102000000, 0x15),
      (0x800800038c00000007ff00f000000000000000000000000000730000000007fe0f800000000ffc1f00000000000000000000ffffff81f80000100000000, 0x54),
      (0x800800038c00000007ff00f000000000000000000000000000730000000007fe0f800000000ffc1f00000000000000000000ffffff81f80000200000000, 0x64),
      (0x400380080880043800000e007f80000201c00007800000000ffc0000070000000e007f800000001e00ffc000000000000001ff80000fffff800000000f00000000, 0x78),
      (0x3c0fe0000003c0fe0000e78000030c000000383fc00000f00003e18000000000000000000000001b00007078000000000000000fb00000000790000f01000000, 0x3e)]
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
