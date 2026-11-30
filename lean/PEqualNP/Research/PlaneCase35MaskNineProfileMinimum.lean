import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35MaskNineProfileMinimum :
    let raw : List Nat := [0x1,
      0x2,
      0x4,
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
      0x8000,
      0x10000,
      0x20000,
      0x40000,
      0x100000,
      0x200000,
      0x800000,
      0x10000000,
      0x40000000,
      0x80000000,
      0x100000000,
      0x200000000,
      0x800000000,
      0x1000000000,
      0x4000000000,
      0x8000000000,
      0x10000000000,
      0x40000000000,
      0x80000000000,
      0x100000000000,
      0x400000000000,
      0x800000000000,
      0x1000000000000,
      0x8000000000000,
      0x1000008,
      0x400000008,
      0x401000000,
      0x402000000,
      0x2000000008,
      0x2001000000,
      0x2002000000,
      0x2400000000,
      0x2000000000008,
      0x2000001000000,
      0x2000400000000,
      0xb000000,
      0x1db080583dc5502000540000000000000000000000000000006d5001f62000310000001c2000d8442000002d1408000000000a4040000000000001000000,
      0x1db080583dc5502000540000000000000000000000000000006d5001f62000310000001c2000d8442000002d1408000000000a4040000000000002000000,
      0xb8007000077f800000000118007d6ca0000520000000000a0000b01c0000000000890056be900000000000000000000000000025c0400000175040000000000000,
      0xb83430c0077f80000000001d000d60a01a1160000000001fe000e01d0000000000a3001606900000000000000000000000000007c0600000074040000000000000,
      0x47c38120000000208000000072800003e1c092003a40272000a40922800000a000002b8000000000001001700000200c02800000000f2aebc80d80000000000000,
      0x8888005e800c00e02b380000000000000000000000000000003002ec00e408f800001c01fc7c7c000078fdcf00001ff802011e01f800000000000000000,
      0x45c381288080002800c000003380000361c09587c7c3d9e00ffc0002830000c000000f800000000000c7c00000001cf0000000000001e01f800000000000000000,
      0x1e4009ed8586c3fa01000082278f65e2f9040800100436d01fd001b908038400d84a0001020800000488800000000000008,
      0x1e4009ed8586c3fa01000082278f65e2f9040800100436d01fd001b908038400d84a0001020800000488800000400000000,
      0x1e4009ed8586c3fa01000082278f65e2f9040800100436d01fd001b908038400d84a0001020800000488800002000000000,
      0x880804038c1f000007f800000000000000000000000000000273001e200007f800000040000ffc1f000003ffc03800000000fffffc80d80000000000008,
      0x880804038c1f000007f800000000000000000000000000000273001e200007f800000040000ffc1f000003ffc03800000000fffffc80d80000400000000,
      0x880804038c1f000007f800000000000000000000000000000273001e200007f800000040000ffc1f000003ffc03800000000fffffc80d80002000000000,
      0x1e4009ed8586c3fa01000082278f65e2f9040800100436d01fd001b908038400d84a000102080000048880000000a000000,
      0x890120000000822a055402a282905c448090101248052010a409228085440954408a89016c000091001352d821400926b6429022952aabc8adb0000001000000,
      0x1f00007ffffe00000000000003e0000fffffc00000000000007fffc000000000000003fffffffffffff80000000000000000000000000000000002000008,
      0x7c00010f000780001fff0000000000000000f80003fffe00000000078003ffff00000000003ffe00000000007fffffffffe000000000000000000000002000008,
      0x4603ce0888804628c0f00fe033f00f0281ee0207b803e6000fff1fe0233030e20f1c0fe0f802041e38c7c1f007f01cfc0381fff81f81e01ff81f80000000000000,
      0x3fc0fe000007bc0fe31f0e78000030de4009ff87ffc3fe0f0000be3f8f65e2f904080010043ede1ff001bf0f87fc00d87be00102fb00000488f90000008000000,
      0xb93c0448878043f8c1f001ffffa00101fe3ffff87ffc005ff000025527301fe201ffffe0f803c401ffffc1f0007ffffc0380007fffffffffd80f80000000000000,
      0xbbfc7fe8878043f8c1f001fffff00f011e300ff8403c3ffff003e00027301fe201ffffe00003c401ffffc1f0007ffffc0380007ffffffffff80d80000000000000,
      0xbbfc7fe8878043f8c1f001fffff00f01fe3ffff87ffc3ffff003ffffa73009e200127f80c003c401ffffc1f000083ffc03800046104fffffe81d80000000000000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 44 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 44 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0x4,
      0x10,
      0x3,
      0x9,
      0xa,
      0x41,
      0x42,
      0x148,
      0x228,
      0x4a0,
      0x8a0,
      0xcc0,
      0xf00]
  let hits := fun (rows : Finset (Fin 12)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have six : ∀ rows : Finset (Fin 12), hits rows masks → 7 ≤ rows.card := by
    let search : Nat → List Nat → Bool := Nat.rec (fun ms => ms.isEmpty)
        (fun _ next ms => match ms with
          | [] => true
          | m :: _ => (List.range 12).any (fun r =>
              m.testBit r && next (ms.filter fun t => !t.testBit r)))
    have complete (k : Nat) (rows : Finset (Fin 12)) (ms : List Nat)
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
    have exhausted : search 6 masks = false := by decide +kernel
    intro rows covers
    by_contra small
    have := complete 6 rows masks (by omega) covers
    simp [exhausted] at this
  constructor
  · refine ⟨{0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 51, 336, 376, 461}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 28, 30, 31, 32, 33, 35, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x4544458bbb88a8575444888b88b3530350335444544444444989958aaa53536399a8a9a35589060a8a9a5754888448a8a375037574444464644644884646aa5b8bb00a0575000404b04b8b8bb88a85555b8a8bbbbb88a855558bba8bbbb04040888a5555757557004044a08a88a444b8b9989355a9890a860a58aaa35593a99a863a57504a004004a03375757404644a404444464a64668aaa8399088895555aaa8a8aaa55033555550a83aa8a9a0060aa8aa55558a8aaaaaa3555035555a90a80603aa8a0aa8aa557555575704a040444a088a8a48a363755706060636575777a04a444a464aa8aa46a0020000000000010000000008036000000000000000000002000 : Nat) >>> (4*r.val)) % 16 % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12)
    let pairs : List (Nat × Nat) := [(0x2000000000008, 0x4),
      (0xb8007000077f800000000118007d6ca0000520000000000a0000b01c0000000000890056be900000000000000000000000000025c0400000175040000000000000, 0x10),
      (0x2400000000, 0x3),
      (0x402000000, 0x9),
      (0x2002000000, 0xa),
      (0x401000000, 0x41),
      (0x2001000000, 0x42),
      (0xb000000, 0x148),
      (0x1db080583dc5502000540000000000000000000000000000006d5001f62000310000001c2000d8442000002d1408000000000a4040000000000002000000, 0x228),
      (0x8888005e800c00e02b380000000000000000000000000000003002ec00e408f800001c01fc7c7c000078fdcf00001ff802011e01f800000000000000000, 0x4a0),
      (0x45c381288080002800c000003380000361c09587c7c3d9e00ffc0002830000c000000f800000000000c7c00000001cf0000000000001e01f800000000000000000, 0x8a0),
      (0x890120000000822a055402a282905c448090101248052010a409228085440954408a89016c000091001352d821400926b6429022952aabc8adb0000001000000, 0xcc0),
      (0x3fc0fe000007bc0fe31f0e78000030de4009ff87ffc3fe0f0000be3f8f65e2f904080010043ede1ff001bf0f87fc00d87be00102fb00000488f90000008000000, 0xf00)]
    have source : ∀ m ∈ masks, ∃ p ∈ pairs, p.2 = m ∧ p.1 ∈ raw := by decide +kernel
    have translate : ∀ p ∈ pairs, ∀ r : Fin 520, Nat.testBit p.1 r.val = true →
        r ∉ forced ∧ Nat.testBit p.2 (assign r).val = true := by decide +kernel
    have lower := six ((rows \ forced).image assign) (by
      intro m hm
      obtain ⟨p, hp, rfl, hraw⟩ := source m hm
      obtain ⟨r, hr, on⟩ := cover _ hraw
      obtain ⟨free, good⟩ := translate p hp r on
      exact ⟨assign r, Finset.mem_image_of_mem assign (Finset.mem_sdiff.mpr ⟨hr, free⟩), good⟩)
    have upper : ((rows \ forced).image assign).card ≤ (rows \ forced).card := Finset.card_image_le
    rw [Finset.card_sdiff_of_subset sub] at upper
    have size : forced.card = 37 := by decide +kernel
    omega
