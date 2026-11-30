import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35MaskFourteenProfileMinimum :
    let raw : List Nat := [0x1,
      0x2,
      0x4,
      0x8,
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
      0x2000010,
      0x1000030,
      0x3000020,
      0x3000040,
      0x3000080,
      0x440380088880042800c00e003380000200c00006800340000ef40000030020400e000c800000001e00458000068014e000016c800001a013000000000000000040,
      0x440380088880042800c00e003380000200c00006800340000ef40000030020400e000c800000001e00458000068014e000016c800001a013000000000000000080,
      0x88080403841f000007fd00e000000000000000000000000002730016200005ca0d0000400006d8190000037ec038000000007bf33681900000000000040,
      0x88080403841f000007fd00e000000000000000000000000002730016200005ca0d0000400006d8190000037ec038000000007bf33681900000000000080,
      0xeeeffba0000000a000000400f2d00003fefad2101a48272010a71da28000042005e088a000000000910001100020600c028040d820872a23680900000000000080,
      0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800000002000040,
      0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800000002000080,
      0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a308000006888000000000000d0,
      0x6f5851fa8bac0d000e8000000ceec127589d4e50e00800000000000000000003ef5f6e6d888406da17e291412c0294009510021000000001000020,
      0x6f5851fa8bac0d000e8000000ceec127589d4e50e00800000000000000000003ef5f6e6d888406da17e291412c0294009510021000000003000000,
      0x2ec0ba000006bc0723190a48000020800000ef85b6c3fb550034da280000000000000000003ed41ff001b90907a400d87a4005a348000006889000000000000d0,
      0x2ec0ba000006bc0723190a480000208ee0adab81b6c07a150000da2b8365e03901680004043c5403f000190907a400003a40000148000000009000000000000d0,
      0x2ec0ba000006bc0723190a480000209f6321ef85b4c2e24500101a0e8d0562e116480210002cc40db0002101072400c07840018248000000801000000000000d0,
      0xfc03f0088080403841f004107ff00e0201c520000000000000a41000273001e204807fe0f8000400007d8190000037ec038042a0000fbffbf81900000000000030,
      0x1fe3adef85b6c3fb550034da2f8f65e2f917680214043ed41ff001b90907a400d87a4005a34800000688900000000000010,
      0x1fe3adef85b6c3fb550034da2f8f65e2f917680214043ed41ff001b90907a400d87a4005a34800000688900000000000040,
      0x1fe3adef85b6c3fb550034da2f8f65e2f917680214043ed41ff001b90907a400d87a4005a34800000688900000000000080,
      0x2cc022000004ac04210102080000001fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800000000000010,
      0x2cc022000004ac04210102080000001fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800000000000040,
      0x2cc022000004ac04210102080000001fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800000000000080,
      0x88f8047f841f00facffd00e0000000000000000000000000027303f620fffdca0d003c41fff6d819006fa77ec03816cdab487bf33681900000000000010,
      0x6ec3fba88080403841f000007fd00e03e0fad686db437fa00ef7fdaaa730016200005ca0d0000400006d8190000037ec038000000007bf33681900000000000010,
      0x1bdf8b6f5851fa8bac0d000e8000000ceec127589d4e50e0083f3abb428a1f5400d203ef5f6e6d888406da17e291412c0294009510021000000002000000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 49 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 49 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0x6,
      0x11,
      0x22,
      0x24,
      0x49,
      0xe0,
      0x9a,
      0x9c]
  let hits := fun (rows : Finset (Fin 8)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have residualLower : ∀ rows : Finset (Fin 8), hits rows masks → 4 ≤ rows.card := by
    let search : Nat → List Nat → Bool := Nat.rec (fun ms => ms.isEmpty)
        (fun _ next ms => match ms with
          | [] => true
          | m :: _ => (List.range 8).any (fun r =>
              m.testBit r && next (ms.filter fun t => !t.testBit r)))
    have complete (k : Nat) (rows : Finset (Fin 8)) (ms : List Nat)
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
  · refine ⟨{0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 172, 483}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x168bad145c00145005dada28a00c35a28b40000b46000000000b68a00004924920024820904fe0fecfb0dc48051389f61a7f24e27bc7144db0186024be8900020a200db6006db0d80c37180206db6030041230d88000000200030c00000c003fbf8fef146db79fcfec1a8b86c03e1ce041406001b0d67e281061addb092be050c5958006030d80104838a27140800000c0514500600012082860580000000000000000000000000d0000000000008ea000 : Nat) >>> (3*r.val)) % 8 % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8)
    let pairs : List (Nat × Nat) := [(0x2000010, 0x6),
      (0xeeeffba0000000a000000400f2d00003fefad2101a48272010a71da28000042005e088a000000000910001100020600c028040d820872a23680900000000000080, 0x11),
      (0x3000020, 0x22),
      (0x1000030, 0x24),
      (0x440380088880042800c00e003380000200c00006800340000ef40000030020400e000c800000001e00458000068014e000016c800001a013000000000000000040, 0x49),
      (0x6f5851fa8bac0d000e8000000ceec127589d4e50e00800000000000000000003ef5f6e6d888406da17e291412c0294009510021000000001000020, 0xe0),
      (0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800000002000040, 0x9a),
      (0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a308000006888000000000000d0, 0x9c)]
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
