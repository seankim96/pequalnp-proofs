import Mathlib.Data.Nat.Basic

/-- Ten rows are necessary for the nineteen maximal row types of the five receiver witnesses. -/
theorem PEqualNP.Research.PlaneReceiverTenRowLowerBound :
∀ (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 : Nat),
    1 ≤ r0 →
    1 ≤ r1 →
    1 ≤ r2 →
    1 ≤ r3 →
    1 ≤ r4 →
    1 ≤ r5 + r6 + r7 →
    1 ≤ r5 + r6 + r8 →
    1 ≤ r5 + r7 + r8 →
    1 ≤ r6 + r7 + r8 →
    1 ≤ r9 + r10 + r12 →
    1 ≤ r9 + r11 + r13 + r15 + r16 →
    1 ≤ r9 + r10 + r11 + r12 + r13 + r14 →
    1 ≤ r10 + r11 + r14 + r15 + r17 →
    1 ≤ r12 + r13 + r14 + r16 + r17 →
    1 ≤ r18 →
    1 ≤ r15 + r16 + r17 + r18 →
    1 ≤ r15 + r16 + r17 + r18 →
    1 ≤ r18 →
    1 ≤ r18 →
    10 ≤ r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 + r10 + r11 + r12 + r13 + r14 + r15 + r16 + r17 + r18 := by
  intro r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have g5 : 2 ≤ r5 + r6 + r7 + r8 := by omega
  have g9 : 3 ≤ r9 + r10 + r11 + r12 + r13 + r14 + r15 + r16 + r17 + r18 := by omega
  omega
