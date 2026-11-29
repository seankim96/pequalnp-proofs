import Mathlib.Data.Finset.Card

/- The 7 maximal profiles of seven residual constraints for the case-35 (6,19,2) branch. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Research.PlaneCase35MaskSixProfileMinimum :
    let raw : List Nat := [0x1,
      0x2,
      0x4,
      0x8,
      0x400,
      0x800,
      0x1000,
      0x2000,
      0x8000,
      0x20000,
      0x40000,
      0x100000,
      0x200000,
      0x10000000,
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
      0x40000000000,
      0x400000000000,
      0x800000000000,
      0x8000000000000,
      0x4100,
      0x400100,
      0x2000000004000,
      0x3400000,
      0x200270040070002700000000707ff000000000000000000000000000000000100080005e00000000000000000000200020004020000f2000102000020003004000,
      0x808c0000020119100024c0210260801801200004041210124001980800800018020004210000000608800000001000100,
      0x808c0000020119100024c0210260801801200004041210124001980800800018020004210000000608802000001000000,
      0x110300440400038140003400040c0002c0160002100002801c0001a000000000d8400005a20000000688000000001000100,
      0x2009800000210030218084000002080000002007000000c00003818000000000000000000080c00200000070460000031c00000c200000000710000001004000,
      0x2009800000210030218084000002080000002007000000c00003818000000000000000000080c00200000070460000031c00000c200000000710000001400000,
      0x3fc0fe000007bc0fe31f0e78000030c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001004000,
      0x1fe3ad4404020399500034c0278f65e2f9176802140412901e4001b808008000d8420005a30000000688800000000004000,
      0x1fe3ad4404020399500034c0278f65e2f9176802140412901e4001b808008000d8420005a30000000688800000000400000,
      0x3fc0fe000007bc0fe31f0e78000030c0000012027900040e00003c18000000000000000000080e00200006078478000031e00000f300000000790000000000100,
      0x3fc0fe000007bc0fe31f0e78000030c0000012027900040e00003c18000000000000000000080e00200006078478000031e00000f300000000792000000000000,
      0x100088880043801c00e007ff00c0000800002000100000bf40000273021e20e007fe0f800001e00ffc18007803ffc0001ff80000ffffff81800020000404000,
      0x7c03f0088080003801c000007ff00c0201c520078003c0000ffcb01c273001e200007fe0f800000000ffc18000003ffc00000000000ffffff81800020000404000,
      0x4403c0088880043801c00f007ff00c0201c400078003c0000ffc1000070021c00e087fc0b800001e00ffc00007803ff00001ffa0000fffff901000020000404000,
      0x7c03f0088080003801c000007ff00c03e1fff407c003f9800ffffc1e273001e200007fe0f800000000ffc18000003ffc00000000000ffffff81800000000400000,
      0x3fc0fe000007bc0fe31f0e78000030dfe3ad56067b039d5e0034fc3f8f65e2f917680214041a9e1e6001be0f84f800d873e005a3f300000688f90000000000000,
      0xf80000088f80043801c00f187ff00c03fffff447c020801f0108001427303fe20fffffe0f801001fe4ffc18007883ffc0001fffff04ffffff81800020000404000,
      0xfc03f0088f80043801c00f187ff00c011e3004444023f99f0c03e00027303fe20fffffe0f801001fe4ffc18007883ffc0001fffff04ffffff81800020000404000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 32 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 32 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0x5,
      0x9,
      0xa,
      0x12,
      0x50,
      0x60,
      0x2c]
  let hits := fun (rows : Finset (Fin 7)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have four : ∀ rows : Finset (Fin 7), hits rows masks → 4 ≤ rows.card := by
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
    have exhausted : search 3 masks = false := by decide +kernel
    intro rows covers
    by_contra small
    have := complete 3 rows masks (by omega) covers
    simp [exhausted] at this
  constructor
  · refine ⟨{0, 1, 2, 3, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 46, 47, 51, 368}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {0, 1, 2, 3, 10, 11, 12, 13, 15, 17, 18, 20, 21, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 46, 47, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x10006666666610011166666660010000000000011100000666606666100111666666600066000666660000666006666111000001111111111100660000660555555550005550505505050605600000056006666056000000555005560505056660000000000055050055666600005665555000555505500505555000515555500500051555055050000000015111150500000005000005605050056660000555500560000000000005505556600000566660000600566660100000000055055010056600566660010000000515505000556666006611110010000000000000055150005010566660060040000000100000000000000033000000000100000200000000 : Nat) >>> (4*r.val)) % 16 % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7)
    let pairs : List (Nat × Nat) := [(0x400100, 0x5),
      (0x3400000, 0x9),
      (0x200270040070002700000000707ff000000000000000000000000000000000100080005e00000000000000000000200020004020000f2000102000020003004000, 0xa),
      (0x2000000004000, 0x12),
      (0x3fc0fe000007bc0fe31f0e78000030c0000012027900040e00003c18000000000000000000080e00200006078478000031e00000f300000000792000000000000, 0x50),
      (0x3fc0fe000007bc0fe31f0e78000030dfe3ad56067b039d5e0034fc3f8f65e2f917680214041a9e1e6001be0f84f800d873e005a3f300000688f90000000000000, 0x60),
      (0x808c0000020119100024c0210260801801200004041210124001980800800018020004210000000608800000001000100, 0x2c)]
    have source : ∀ m ∈ masks, ∃ p ∈ pairs, p.2 = m ∧ p.1 ∈ raw := by decide +kernel
    have translate : ∀ p ∈ pairs, ∀ r : Fin 520, Nat.testBit p.1 r.val = true →
        r ∉ forced ∧ Nat.testBit p.2 (assign r).val = true := by decide +kernel
    have lower := four ((rows \ forced).image assign) (by
      intro m hm
      obtain ⟨p, hp, rfl, hraw⟩ := source m hm
      obtain ⟨r, hr, on⟩ := cover _ hraw
      obtain ⟨free, good⟩ := translate p hp r on
      exact ⟨assign r, Finset.mem_image_of_mem assign (Finset.mem_sdiff.mpr ⟨hr, free⟩), good⟩)
    have upper : ((rows \ forced).image assign).card ≤ (rows \ forced).card := Finset.card_image_le
    rw [Finset.card_sdiff_of_subset sub] at upper
    have size : forced.card = 28 := by decide +kernel
    omega
