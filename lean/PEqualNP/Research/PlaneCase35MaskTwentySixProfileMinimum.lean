import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35MaskTwentySixProfileMinimum :
    let raw : List Nat := [0x4,
      0x8,
      0x20,
      0x40,
      0x80,
      0x200,
      0x400,
      0x800,
      0x40000,
      0x200000,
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
      0x40000000000,
      0x80000000000,
      0x200000000000,
      0x400000000000,
      0x800000000000,
      0x4000000000000,
      0x8000000000000,
      0x110003,
      0x3110000,
      0x100003000002,
      0x100003000010,
      0x100003010000,
      0x100003100000,
      0x110000010010,
      0x110000110000,
      0x1100000010010,
      0x1100000110000,
      0x3010003,
      0x3100003,
      0x10003010010,
      0x110000010003,
      0x1000003010010,
      0x1100000010003,
      0x1010003010001,
      0x13500b2800100a800000000080000000000000000000000000180a8000800000000200000000000000000000000000000000000000000000000000000000,
      0x9a805b400c3e000001d00000000000000000001c3e00600000d200e80000048000000600000000040000003100002,
      0x890120000000800000040280000000448090101248052010a409228000040004408000000000009100000000214000000042902290000000000000000b010010,
      0x890120000000800000040280000000448090101248052010a409228000040004408000000000009100000000214000000042902290000000000100000b010000,
      0x208000000072f00100000000000000000000000000000000a000002be028000000001001700000200c02800000000f2aebf80f80000000100000,
      0x208000000072f00100000000000000000000000000000000a000002be028000000001001700000200c02800000000f2aebf80f80000000000003,
      0x208000000072f00100000000000000000000000000000000a000002be028000000001001700000200c02800000000f2aebf80f81010000000001,
      0x8901200000008000000402a2800000448090101248052010a409228000040004408a800000000091000150002140080280429022952aabc80d80000000000010,
      0x8901200000008000000402a2800000448090101248052010a409228000040004408a800000000091000150002140080280429022952aabc80d81000000000000,
      0x8901200000008000000402a2800000448090101248052010a409228000040004408a800000000091000150002140080280429022952aabc80d80000000000003,
      0x4603ce00000000208000044072f0010281ee02003800260000a71fe0000000a005002be028000000101001700020200c028042f80b8f2aebf80f80110000000010,
      0x4603ce00000000208000044072f0010281ee02003800260000a71fe0000000a005002be028000000101001700020200c028042f80b8f2aebf80f81100000000010,
      0x890120000000822a055402a282905c448090101248052010a409228085440954408a89016c000091001352d821400926b6429022952aabc8adb000000b010000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 33 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 33 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0x8,
      0x10,
      0x3,
      0x5,
      0x6]
  let hits := fun (rows : Finset (Fin 5)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have residualLower : ∀ rows : Finset (Fin 5), hits rows masks → 4 ≤ rows.card := by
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
    have exhausted : search 3 masks = false := by decide +kernel
    intro rows covers
    by_contra small
    have := complete 3 rows masks (by omega) covers
    simp [exhausted] at this
  constructor
  · refine ⟨{2, 3, 5, 6, 7, 9, 10, 11, 16, 18, 21, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 46, 47, 50, 51, 421, 492}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {2, 3, 5, 6, 7, 9, 10, 11, 18, 21, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 46, 47, 50, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x301b0c300000061b018600020000803000000618600000000000124020924000000004600000000000000000000000000000000000000000000000000000000000000000000000000000003600000618600000820000600000000000020824920000020818000000000000000000000000004000000004124000000000000000020000000900000020800000000000000000000000000924020820920824924800000924800000000000000000000009004002000000000009 : Nat) >>> (3*r.val)) % 8 % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)
    let pairs : List (Nat × Nat) := [(0x13500b2800100a800000000080000000000000000000000000180a8000800000000200000000000000000000000000000000000000000000000000000000, 0x8),
      (0x208000000072f00100000000000000000000000000000000a000002be028000000001001700000200c02800000000f2aebf80f80000000100000, 0x10),
      (0x100003000002, 0x3),
      (0x110000010010, 0x5),
      (0x3010003, 0x6)]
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
    have size : forced.card = 29 := by decide +kernel
    omega
