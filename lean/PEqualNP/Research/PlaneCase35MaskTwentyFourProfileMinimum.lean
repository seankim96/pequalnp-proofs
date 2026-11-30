import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35MaskTwentyFourProfileMinimum :
    let raw : List Nat := [0x1,
      0x2,
      0x4,
      0x8,
      0x10,
      0x40,
      0x80,
      0x400,
      0x800,
      0x1000,
      0x2000,
      0x8000,
      0x40000,
      0x100000,
      0x200000,
      0x400000,
      0x800000,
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
      0x1000000000000,
      0x2000000000000,
      0x4000000000000,
      0x8000000000000,
      0x18000000,
      0x100003000000,
      0x400003000000,
      0x800003000000,
      0x7800fe31f0000000030c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00001000000,
      0x3fc0fe000007bc0fe31f0e78000030c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000100001000000,
      0x3fc0fe000007bc0fe31f0e78000030c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00001000000,
      0x800040000800e0023800000000000000000000000000000020020000e000e800000001e00078000078010e00001ff800001a01f800000f00010000000,
      0x80007c000000e028000000000000000000000000000000000003e000e4080000003c01fff00000007ffc0000001ff902290000000000000000b000000,
      0x88880042800c00e0033800000000000000000000000000000030020c00e000f800000001e00c7c00007801cf00001ff800001e01f800000f00020000000,
      0x78f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800100000000000,
      0x78f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800400002000000,
      0x78f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800800002000000,
      0x78f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800a00000000000,
      0xffffffe4207490a7ae057453f2fff17c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000100001000000,
      0x80005c000800e02a380000000000000000000000000000002002e000e408e800001c01fc7078000078fd0e00001ff802011a01f800000000000000000,
      0x78f65e2f917680214043ede1ff001bf0f87fc00d87be005a3fb00000688f90400000000000,
      0x78f65e2f917680214043ede1ff001bf0f87fc00d87be005a3fb00000688f90800000000000,
      0x888804638c1f00fe07ff00f00000000000000000000000000273031e20f1c7fe0f802041e38ffc1f007f03ffc0381fff81f8ffffff81f80f00000000000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 36 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 34 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0x1,
      0x6,
      0x48,
      0x1a,
      0x2c,
      0x70]
  let hits := fun (rows : Finset (Fin 7)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have residualLower : ∀ rows : Finset (Fin 7), hits rows masks → 4 ≤ rows.card := by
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
  · refine ⟨{0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 15, 18, 20, 21, 22, 23, 24, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 48, 49, 50, 51, 275, 461}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 15, 18, 20, 21, 22, 23, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 48, 49, 50, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x92492400002492484004004004000000492892504002492484890012494902480492120124000000000090002400000000000000000000000000000000000000000000000000000000000000000000000001b6c12db61b0196db04b0db6c064961b61b0c004924300061800001800361b0d86002496db6d86480092486c36c06000c00092436c00182480492d86c00180c30002492492586c30036000c000024900000024925b0c00c00c00000000553000000000010021000000000000000000 : Nat) >>> (3*r.val)) % 8 % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7)
    let pairs : List (Nat × Nat) := [(0x18000000, 0x1),
      (0x3fc0fe000007bc0fe31f0e78000030c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00001000000, 0x6),
      (0x78f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800100000000000, 0x48),
      (0x100003000000, 0x1a),
      (0x88880042800c00e0033800000000000000000000000000000030020c00e000f800000001e00c7c00007801cf00001ff800001e01f800000f00020000000, 0x2c),
      (0x78f65e2f9176802140436d01fd001b908038400d84a0005a30800000688800400002000000, 0x70)]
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
    have size : forced.card = 32 := by decide +kernel
    omega
