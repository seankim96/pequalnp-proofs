import Mathlib.Data.Finset.Card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35SevenWireMinimumTests :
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
      0x13500b2800100a800000000080000000000000000000000000180a8000800000000200000000000000000000000000000000000000000000000000000000,
      0x153030d805c410200000302100000000000000000000000000685000362000006208001c200000042000000004080000000000000010000000000b000000,
      0x307f800000102000007d6fa00000000000000000000000000000003620000076fe90000000000000000000040800000000000000375240000000000000,
      0x5007f8005c4000000007d6fa00000000000000000000000000050000000000076fe90000000000420000000000000000000000000375240000000000000,
      0x153036d805c410200000752520000000000000000000000000685000362000006248801c2000000420000000040800000000000000310000000000000000,
      0x153071d805c410200000306300000000000000000000000000685000362000007638101c2000000420000000040800000000000000104200000000000000,
      0x380030c5007f800504000000000d60a120116000408000000000e01d00400000000000160690000000000400000000000000000000000000074040000000000000,
      0x394030c0307f800000002000000d60a000116000000008400000e01d00000014200000160690000000000000000000000800000000000000074040000000000000,
      0xb81410450536800504000019000520213a116000408000172000400400400000002200020080000000000400000000000000000640400000010000000000000000,
      0xb83430c5037180050400000500006001321020004080000ce00020010040000000a1001600100000000004000000000000000001c0200000004000000000000000,
      0xb95410403536800000002019000520201a116000000008572000400400000014202200020080000000000000000000000800000640400000010000000000000000,
      0xb97430c0337180000000200500006000121020000000084ce00020010000001420a1001600100000000000000000000008000001c0200000004000000000000000,
      0x80342080074f00000000001d000d40a01a0140000000001fe000e01d0000000000a3001406900000000000000000000000000007c0600000074040000000000000,
      0x80007c000000e028000000000000000000000000000000000003e000e4080000003c01fff00000007ffc0000001ff902290000000000000000b000000,
      0x80005c000800e02a380000000000000000000000000000002002e000e408e800001c01fc7078000078fd0e00001ff802011a01f800000000000000000,
      0xbb5456553130d805c410206100302101b236278068802a4420010040685000362124006208001c2000000420000000040800002841000000100000000000000000,
      0x1fe3adff87ffc3ff5f0034fe3f8f65e2f917680214043ede1ff001bf0f87fc00d87be005a3fb00000688f90000000000000]
    let covers := fun (rows : Finset (Fin 520)) => ∀ m ∈ raw, ∃ r ∈ rows, Nat.testBit m r.val = true
    (∃ rows : Finset (Fin 520), rows.card = 52 ∧ covers rows) ∧
      ∀ rows : Finset (Fin 520), covers rows → 52 ≤ rows.card := by
  intro raw covers
  let masks : List Nat := [0x20,
      0xf,
      0x17,
      0x1b,
      0x1d,
      0x1e]
  let hits := fun (rows : Finset (Fin 6)) (ms : List Nat) =>
    ∀ m ∈ ms, ∃ r ∈ rows, Nat.testBit m r.val = true
  have residualLower : ∀ rows : Finset (Fin 6), hits rows masks → 3 ≤ rows.card := by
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
    have exhausted : search 2 masks = false := by decide +kernel
    intro rows covers
    by_contra small
    have := complete 2 rows masks (by omega) covers
    simp [exhausted] at this
  constructor
  · refine ⟨{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 92, 225, 233}, ?_, ?_⟩ <;> decide +kernel
  · intro rows cover
    let forced : Finset (Fin 520) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51}
    have fixed : ∀ r ∈ forced, 2 ^ r.val ∈ raw := by decide +kernel
    have sub : forced ⊆ rows := by
      intro r hr
      obtain ⟨s, hs, bit⟩ := cover _ (fixed r hr)
      have eq : r = s := Fin.ext (by simpa [Nat.testBit_two_pow] using bit)
      exact eq.symm ▸ hs
    let assign := fun (r : Fin 520) => (⟨((0x20c3012a0006400188256db400c36c00c0002000010b68000028a0000002400006000c0000000000000000000000000000000000000000000000000000000000000000000000000000000904000c300002db68012090010b68140000a0000012106000980000102db42480015b6db6db6d0000000000c001800000016db6db6db40000000080000400000005b6db6da05000028028a05000000000000000004000040008000000000000000000000a2d000000000000000000 : Nat) >>> (3*r.val)) % 8 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6)
    let pairs : List (Nat × Nat) := [(0x80007c000000e028000000000000000000000000000000000003e000e4080000003c01fff00000007ffc0000001ff902290000000000000000b000000, 0x20),
      (0x13500b2800100a800000000080000000000000000000000000180a8000800000000200000000000000000000000000000000000000000000000000000000, 0xf),
      (0x307f800000102000007d6fa00000000000000000000000000000003620000076fe90000000000000000000040800000000000000375240000000000000, 0x17),
      (0x5007f8005c4000000007d6fa00000000000000000000000000050000000000076fe90000000000420000000000000000000000000375240000000000000, 0x1b),
      (0x153036d805c410200000752520000000000000000000000000685000362000006248801c2000000420000000040800000000000000310000000000000000, 0x1d),
      (0x153071d805c410200000306300000000000000000000000000685000362000007638101c2000000420000000040800000000000000104200000000000000, 0x1e)]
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
    have size : forced.card = 49 := by decide +kernel
    omega
