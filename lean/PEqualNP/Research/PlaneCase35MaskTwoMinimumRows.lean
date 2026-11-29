import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/- Exact test-suite size for the 34 minimal signed mismatch masks of the (2,19) guarded OR frontier. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Research.PlaneCase35MaskTwoMinimumRows :
    let clauses : List Nat := [0x10,
      0x40,
      0x80,
      0x200,
      0x400,
      0x800,
      0x20000,
      0x40000,
      0x200000,
      0x10000000,
      0x40000000,
      0x80000000,
      0x100000000,
      0x200000000,
      0x400000000,
      0x800000000,
      0x1000000000,
      0x8000000000,
      0x400000000000,
      0x800000000000,
      0x4000000000000,
      0x8000000000000,
      0x3,
      0xc,
      0x3000020,
      0x3000100,
      0x2000003000000,
      0x10200002100302980000000800800000022070000000a3001008209800008004c08002882c40204800c724612a2735d04000001931100251000000b000000,
      0x880804038c1f000007ff00f00000000000000000000000000070001c000007fc0b800000000ffc06000003ff003000000000fffff901782000000000000,
      0x440380088880042800c00e003380000201c000078003c0000ffc0000030020c00e000f800000001e00c7c00007801cf00001ff800001e01f800002000000000000,
      0x890120080007c000a00e02ab80000000800022071100000bf40100820020000e004e800000801e0227804007c792e00301ff800215bfbf800580000000000100,
      0x890120080007c000a00e02ab80000000800022071100000bf40100820020000e004e800000801e0227804007c792e00301ff800215bfbf800582000000000000,
      0x7fc3ffe880804038c1f000007ff00f0201c52107a783c0400ffcb3dd870001c000007fc0b800000000ffc06000003ff003000000000fffff901780000000000020,
      0x7fc3ffe880804038c1f000007ff00f0201c52107a783c0400ffcb3dd870001c000007fc0b800000000ffc06000003ff003000000000fffff901780000000000100]
    let hits := fun (masks : List Nat) (rows : Finset Nat) =>
      ∀ m ∈ masks, ∃ r ∈ rows, Nat.testBit m r = true
    let exactSize := fun (masks : List Nat) (k : Nat) =>
      (∃ rows : Finset Nat, rows.card = k ∧ hits masks rows) ∧
      ∀ rows : Finset Nat, hits masks rows → k ≤ rows.card
    exactSize clauses 26 ∧ exactSize (clauses.map fun m => m &&& 0xfffffffffffff) 28 := by
  intro clauses hits exactSize
  have lower (masks : List Nat) (k : Nat) (mask : Fin k → Nat)
      (member : ∀ i, mask i ∈ masks)
      (separate : ∀ i j, i ≠ j → (mask i &&& mask j) = 0)
      (rows : Finset Nat) (hit : hits masks rows) : k ≤ rows.card := by
    have witness (i : Fin k) : ∃ r ∈ rows, Nat.testBit (mask i) r = true :=
      hit (mask i) (member i)
    classical
    let pick := fun i => (witness i).choose
    have chosen (i : Fin k) : pick i ∈ rows ∧ Nat.testBit (mask i) (pick i) = true :=
      (witness i).choose_spec
    have bound : (Finset.univ : Finset (Fin k)).card ≤ rows.card := by
      apply Finset.card_le_card_of_injOn pick
      · exact fun i _ => (chosen i).1
      · intro i _ j _ eq
        by_contra ne
        have hi := (chosen i).2
        have hj := (chosen j).2
        change pick i = pick j at eq
        rw [eq] at hi
        have both : (mask i &&& mask j).testBit (pick j) = true := by
          rw [Nat.testBit_and, hi, hj]
          rfl
        rw [separate i j ne] at both
        simp at both
    simpa using bound
  constructor
  · constructor
    · refine ⟨{1, 3, 4, 6, 7, 9, 10, 11, 17, 18, 21, 25, 28, 30, 31, 32, 33, 34, 35, 36, 39, 46, 47, 50, 51, 447}, ?_, ?_⟩ <;> decide +kernel
    · let packed : List Nat := [0x10,
      0x40,
      0x80,
      0x200,
      0x400,
      0x800,
      0x20000,
      0x40000,
      0x200000,
      0x10000000,
      0x40000000,
      0x80000000,
      0x100000000,
      0x200000000,
      0x400000000,
      0x800000000,
      0x1000000000,
      0x8000000000,
      0x400000000000,
      0x800000000000,
      0x4000000000000,
      0x8000000000000,
      0x3,
      0xc,
      0x3000020,
      0x880804038c1f000007ff00f00000000000000000000000000070001c000007fc0b800000000ffc06000003ff003000000000fffff901782000000000000]
      let mask := fun (i : Fin 26) => packed[i.val]!
      apply lower clauses 26 mask
      · decide +kernel
      · decide +kernel
  · constructor
    · refine ⟨{0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 17, 18, 21, 24, 28, 30, 31, 32, 33, 34, 35, 36, 39, 46, 47, 49, 50, 51}, ?_, ?_⟩ <;> decide +kernel
    · let packed : List Nat := [0x10,
      0x20,
      0x40,
      0x80,
      0x100,
      0x200,
      0x400,
      0x800,
      0x20000,
      0x40000,
      0x200000,
      0x10000000,
      0x40000000,
      0x80000000,
      0x100000000,
      0x200000000,
      0x400000000,
      0x800000000,
      0x1000000000,
      0x8000000000,
      0x400000000000,
      0x800000000000,
      0x2000000000000,
      0x4000000000000,
      0x8000000000000,
      0x3,
      0xc,
      0xb000000]
      let mask := fun (i : Fin 28) => packed[i.val]!
      apply lower (clauses.map fun m => m &&& 0xfffffffffffff) 28 mask
      · decide +kernel
      · decide +kernel
