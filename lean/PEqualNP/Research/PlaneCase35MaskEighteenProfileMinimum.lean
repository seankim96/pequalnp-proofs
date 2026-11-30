import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35MaskEighteenProfileMinimum :
    let raw : List Nat := [0x1,
      0x2,
      0x4,
      0x8,
      0x10,
      0x20,
      0x40,
      0x80,
      0x200,
      0x400,
      0x800,
      0x1000,
      0x2000,
      0x8000,
      0x10000,
      0x20000,
      0x40000,
      0x80000,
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
      0x1100000,
      0x2500000,
      0x3200000,
      0x3400000,
      0x3800000,
      0x440180088880040800c00e000380000201c000038001c00003fc0000030020c00e000f800000000e0007c000078000f000001f800000001f800000000000100000,
      0x440180088880040800c00e000380000201c000038001c00003fc0000030020c00e000f800000000e0007c000078000f000001f800000001f800000000000200000,
      0xee0ada98186c07a110000c2238365e0390168000404345003d0001908038400000a0000010800000000800000002600000,
      0xee0ada98186c07a110000c2238365e0390168000404345003d0001908038400000a0000010800000000800000002c00000,
      0xee0ada98186c07a110000c2238365e0390168000404345003d0001908038400000a0000010800000000800000000f00000,
      0x880804018c1f000000f800f00000000000000000000000000273001c200007f80f8000400003fc1f0000003f00380000000001fff801f80000000200000,
      0xdffd8fe0000000808000045382800102efcff2103a48072010a41fe2800004800400ab80280000001110017000214000028002800b900aeb800f80000000200000,
      0xdffd8fe0000000808000045382800102efcff2103a48072010a41fe2800004800400ab80280000001110017000214000028002800b900aeb800f80000000800000,
      0xee0adbb83ffc07e1f0000fe3b8365e03901680004043c5e03f0001f0f87fc00003be00001fb00000000f90000000100000,
      0xee0adbb83ffc07e1f0000fe3b8365e03901680004043c5e03f0001f0f87fc00003be00001fb00000000f90000000200000,
      0xee0adbb83ffc07e1f0000fe3b8365e03901680004043c5e03f0001f0f87fc00003be00001fb00000000f90000000800000,
      0x6f5851fa8bac0d000e80000009ab85b5c0c3e358001d00000000000000000003c7ee2e2fc08d27de83f001481d0014601514001040000001000000,
      0x9ab85b5c0c3e358001d3f3abb428a1f5400d203c7ee2e2fc08d27de83f001481d0014601514001040000002400000,
      0x6f5851fa8bac0d000e80000009ab85b5c0c3e358001d00000000000000000003c7ee2e2fc08d27de83f001481d0014601514001040020002400000,
      0xfc03f00880804038c1f004107ff00f0201c520000000000000a41000273001c204807fc0f8000400003fc1f0000023f0038042a0000f3fff901f80000000500000,
      0x890120080007c000a00e028b8000004480983a177d05a013f4092282203e000e00ce800003c00e3f2781d007ffc2e003801f8002901fbf800d80000000100000,
      0x890120080007c000a00e028b8000004480983a177d05a013f4092282203e000e00ce800003c00e3f2781d007ffc2e003801f8002901fbf800d80000000200000,
      0x890120080007c000a00e028b8000004480983a177d05a013f4092282203e000e00ce800003c00e3f2781d007ffc2e003801f8002901fbf800d80000000800000,
      0x88f8047d8c1f00fff8f800f0000000000000000000000000027303fc20e1fff80f803c40e3f3fc1f007ffc3f003801f801ff01fff801f80000000100000,
      0x88f8047d8c1f00fff8f800f0000000000000000000000000027303fc20e1fff80f803c40e3f3fc1f007ffc3f003801f801ff01fff801f80000000800000,
      0x5fc18fe880804018c1f000000f800f02e1cff383bfc1c7e003fc1fffa73001c200007f80f8000400003fc1f0000003f00380000000001fff801f80000000100000,
      0x5fc18fe880804018c1f000000f800f02e1cff383bfc1c7e003fc1fffa73001c200007f80f8000400003fc1f0000003f00380000000001fff801f80000000800000,
      0xfc03f0088f804438c1f00f187ff00f00000000040003c00a0c00a000273021c20e897fc0f800041e00ffc1f007803ff00381ffa5c04fffff901f80000000c00000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 46 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 44 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0x3,
      0x5,
      0x6,
      0x18,
      0x28,
      0x30]
  let hits := fun (rows : Finset (Fin 6)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have residualLower : ∀ rows : Finset (Fin 6), hits rows masks → 4 ≤ rows.card := by
    let search : Nat → List Nat → Bool := Nat.rec (fun ms => ms.isEmpty)
        (fun _ next ms => match ms with
          | [] => true
          | m :: _ => (List.range 6).any (fun r =>
              m.testBit r && next (ms.filter fun t => !t.testBit r)))
    have complete (k : Nat) (rows : Finset (Fin 6)) (ms : List Nat)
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
    have exhausted : search 3 masks = false := by decide +kernel
    intro rows covers
    by_contra small
    have := complete 3 rows masks (by omega) covers
    simp [exhausted] at this
  constructor
  · refine ⟨{0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 182, 274}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x6c36db6db6c36006db6d86006006006000000000c06006006000006c00000006d80c301b60001b600000000003000018b68b6b6c0aebb5d82c82581b62db2c964b036c016d92800492501b6db6c0003b6db6802ca2481b02412011c9606c00248046d8004120a186db6000001186001000249001049206d80259250030db6c000596d0009248db72c9259400006db00000002ca249200036db600000004b2da250000006186db6db600000000b6da040000000000000000000116a0000000000000000 : Nat) >>> (3*r.val)) % 8 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6)
    let pairs : List (Nat × Nat) := [(0x1100000, 0x3),
      (0x2500000, 0x5),
      (0x3400000, 0x6),
      (0x440180088880040800c00e000380000201c000038001c00003fc0000030020c00e000f800000000e0007c000078000f000001f800000001f800000000000200000, 0x18),
      (0xdffd8fe0000000808000045382800102efcff2103a48072010a41fe2800004800400ab80280000001110017000214000028002800b900aeb800f80000000800000, 0x28),
      (0xee0adbb83ffc07e1f0000fe3b8365e03901680004043c5e03f0001f0f87fc00003be00001fb00000000f90000000200000, 0x30)]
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
    have size : forced.card = 42 := by decide +kernel
    omega
