import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35MaskFifteenProfileMinimum :
    let raw : List Nat := [0x1,
      0x2,
      0x4,
      0x8,
      0x10,
      0x20,
      0x40,
      0x80,
      0x1000,
      0x2000,
      0x4000,
      0x8000,
      0x10000,
      0x20000,
      0x40000,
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
      0x1000000000000,
      0x2000000000000,
      0x4000000000000,
      0x8000000000000,
      0x1000100,
      0x3000200,
      0x3000400,
      0x3000800,
      0x440380088880042800c00e003380000201c000058003c00005cc0000010020c0060003800000001a00c3400005800c500000fb800000600e800000000000000400,
      0x880804038c1d000007ff00500000000000000000000000000253001e2000033e04800040000fb41f000002d5c00800000000e6ceef80880000000000200,
      0x880804038c1d000007ff00500000000000000000000000000253001e2000033e04800040000fb41f000002d5c00800000000e6ceef80880000000000400,
      0x880804038c1d000007ff00500000000000000000000000000253001e2000033e04800040000fb41f000002d5c00800000000e6ceef80880000000000800,
      0x890020080006c000800e02ab80000044809858107d15a011c4082200203e00064082800003401bfd2301d005b9c0480080fb9022942caec80880000000000100,
      0x890020080006c000800e02ab80000044809858107d15a011c4082200203e00064082800003401bfd2301d005b9c0480080fb9022942caec80880000000000400,
      0x890020080006c000800e02ab80000044809858107d15a011c4082200203e00064082800003401bfd2301d005b9c0480080fb9022942caec80880000000000800,
      0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800000000000200,
      0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800000002000400,
      0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800000002000800,
      0x3dc066000005ac0ce1070638000010400000fd878fc3ff530034c62000000000000000000036d21fd001bf08839c00d84a2005a33900000688880000000000e00,
      0xffdfd660000000a080000453f2f00103fffff2103848272010870c62000004a00560a3e008000000911001700021600c008042f8239e28eaf80880000000000800,
      0x1fe3adfd878fc3ff530034c6278f65e2f9176802140436d21fd001bf08839c00d84a2005a33900000688880000000000400,
      0x1fe3adfd878fc3ff530034c6278f65e2f9176802140436d21fd001bf08839c00d84a2005a33900000688880000000000800,
      0x1000888804438c1d00e007ff00d0000800002000100000bf40000273021e20e007fe0f800041e00ffc1f007803ffc0081ff80000ffffff81880000000000100,
      0x7c03f00880804038c1d000007ff00d0201c520078003c0000ffcb01c273001e200007fe0f800040000ffc1f000003ffc00800000000ffffff81880000000000100,
      0xfc03f0088f804438c1d00f187ff00d00000000040003c00a0c00a000253021e20e8933e04800041e00fb41f007803ffc0081ffa5c04feceef80880000000000100,
      0x88d8046f8c1d00f7bfff0050000000000000000000000000025303fe20776b3e04803441bfdfb41f005b9ed5c0080fbfe73de6ceef80880000000000100,
      0x7fc3d66880804038c1d000007ff00503e1fff785f8c3ffe005cf4c66253001e2000033e04800040000fb41f000002d5c00800000000e6ceef80880000000000100,
      0x3dc066000005ac0ce10706380000105fe3adfd878fc3ff530034c6278f65e2f9176802140436d21fd001bf08839c00d84a2005a33900000688880000000000000,
      0x4603c60888804638c1d00f607ff00d0281ee0205b803e60007cf1c60253031e2071c73e0f802041a38ff41f007b03ffc0080fbf8138e7ffef81880000000000100,
      0x4603c60888804638c1d00f607ff0050281ee0207b803e6000fff0c60273031e20f143fe04802041e38ffc1f007b03dfc0081fff8138fecfff80880000000000100]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 46 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 43 ≤ rows.card := by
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
  · refine ⟨{0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 199, 447}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x1010000540000040404040000010044000005000005400000505400000000006aaa95a88a2a8a291628028a55aaa8a220211505a20a008082a81aa2826a858aa82162a28800548022000200a28a20146aaa25005128a820080114a80205011a280208800554562880a00800014000054688080800000000000000000000000180000 : Nat) >>> (2*r.val)) % 4 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
    let pairs : List (Nat × Nat) := [(0x1000100, 0x1),
      (0x440380088880042800c00e003380000201c000058003c00005cc0000010020c0060003800000001a00c3400005800c500000fb800000600e800000000000000400, 0x2),
      (0x1fe3aded8586c3fb510034c2278f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800000000000200, 0x4)]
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
    have size : forced.card = 43 := by decide +kernel
    omega
