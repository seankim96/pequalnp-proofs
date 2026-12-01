import Mathlib.Tactic.Tauto

namespace PEqualNP.Research

private def donors : List (List Nat) := [
  [13], [23], [24], [25], [27], [7, 13],
  [23], [24], [25], [27], [7, 13], [23],
  [24], [25], [27], [2, 13], [2, 14, 23], [2, 24],
  [2], [2, 25], [2, 27], [14], [2], [2, 7, 13],
  [2, 14, 23], [2, 24], [2], [2, 25], [2, 27], [14],
  [13], [24], [13], [27], [7, 13], [24],
  [13], [27], [7, 13], [24], [13], [27],
  [2, 13], [2, 24], [13], [2, 27], [2], [2, 7, 13],
  [2, 24], [13], [2, 27], [2, 24], [13], [2, 27],
  [2, 24], [13], [2, 27], [2], [2, 24], [13],
  [2, 27], [2, 24], [13], [2, 27], [22], [22],
  [22], [2], [2], [3], [3], [3],
  [4], [4], [4], [15], [16], [1],
  [16], [5], [5], [1], [1], [5],
  [1], [17], [18], [18], [6], [6],
  [6], [28], [6], [17], [5], [15],
  [4], [12], [1], [1], [1], [3],
  [1], [1], [26], [1], [1], [1],
  [1], [1], [1], [1], [1], [1],
  [3], [16], [12], [4], [5], [5],
  [3], [3], [32], [32], [32], [32],
  [32], [32], [12], [12], [20], [20],
  [31], [31], [12], [9], [12], [9],
  [9], [9], [9], [17], [26], [6],
  [29], [19], [19], [19], [19], [21],
  [5], [2], [7], [7], [2], [2],
  [2], [2], [8], [8], [8], [8],
  [17], [17], [7], [7], [18], [7],
  [7], [21], [15], [16], [5], [11],
  [20], [11, 33], [9], [9], [9], [9],
  [5], [11], [20], [11, 33], [8], [8],
  [8], [8], [14], [14], [14], [14],
  [14], [30], [30], [16], [14], [10],
  [14], [10], [30], [30], [10, 11]]

private def required : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]

private def alternatives : List (List Nat) := [
  []]

private def reduced : List (List Nat) := [
  ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem PlaneCase35Eight43Subcovers :
    ∀ P : Nat → Prop,
    (∀ r ∈ donors, ∃ i ∈ r, P i) ↔
    (∀ i ∈ required, P i) ∧ (∃ a ∈ alternatives, ∀ i ∈ a, P i) := by
  intro P
  have singletons : ∀ i ∈ required, [i] ∈ donors := by decide
  have sub : ∀ d ∈ reduced, d ∈ donors := by decide
  have dominated : ∀ r ∈ donors,
      (∃ i ∈ required, i ∈ r) ∨ (∃ d ∈ reduced, ∀ i ∈ d, i ∈ r) := by decide
  have choices : (∀ d ∈ reduced, ∃ i ∈ d, P i) ↔
      (∃ a ∈ alternatives, ∀ i ∈ a, P i) := by
    simp [reduced, alternatives]
    <;> tauto
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨j, hj, pj⟩ := h [i] (singletons i hi)
      simpa using (List.mem_singleton.mp hj) ▸ pj
    · exact choices.mp (fun d hd => h d (sub d hd))
  · rintro ⟨must, alternative⟩ r hr
    rcases dominated r hr with ⟨i, hi, hir⟩ | ⟨d, hd, dr⟩
    · exact ⟨i, hir, must i hi⟩
    · obtain ⟨i, hi, pi⟩ := choices.mpr alternative d hd
      exact ⟨i, dr i hi, pi⟩

end PEqualNP.Research
