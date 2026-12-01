import Mathlib.Tactic.Tauto

namespace PEqualNP.Research

private def donors : List (List Nat) := [
  [12], [26], [27], [28], [30], [12],
  [26], [27], [28], [30], [12], [26],
  [27], [28], [30], [13], [13], [33],
  [6], [12], [6], [6, 26], [27], [6],
  [28], [30], [35], [6], [6], [6],
  [36], [24], [24], [34], [2, 6], [2],
  [2, 5, 12], [2, 6], [2, 5, 6, 26], [2, 5, 27], [2, 6], [28],
  [2, 5, 30], [2, 6], [2, 6], [2, 6], [35], [24],
  [24], [34], [5], [5], [2], [23],
  [12], [27], [30], [12], [12], [27],
  [30], [12], [12], [27], [30], [12],
  [12], [27], [30], [12], [2], [2, 5, 12],
  [2, 5, 27], [2, 5, 30], [12], [12], [27], [30],
  [12], [12], [27], [30], [12], [2],
  [2, 5, 12], [2, 5, 27], [2, 5, 30], [12], [12], [27],
  [30], [12], [25], [25], [25], [2],
  [2], [14], [15], [15], [3], [3],
  [3], [16], [1], [17], [17], [4],
  [4], [1], [1], [4], [1], [18],
  [19], [19], [20], [5], [31], [5],
  [20], [18], [4], [16], [11], [1],
  [1], [1], [3], [1], [1], [14],
  [29], [1], [1], [1], [1], [1],
  [1], [1], [1], [1], [14], [17],
  [11], [3], [4], [4], [18], [18],
  [3], [3], [24], [24], [24], [24],
  [11], [11], [11], [11], [18], [14],
  [5], [5], [5], [4], [7], [7],
  [7], [7], [2], [2], [21], [21],
  [32], [20], [10], [10, 22], [22], [8],
  [10], [10, 22], [22], [8], [16], [3],
  [4], [8], [8], [8], [8], [8],
  [4], [8], [7], [7], [7], [7],
  [36], [23], [23], [23], [23], [36],
  [23], [16], [23], [23], [36], [23],
  [10], [10], [9]]

private def required : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]

private def alternatives : List (List Nat) := [
  []]

private def reduced : List (List Nat) := [
  ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem PlaneCase35Ten43BestFloorSubcovers :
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
