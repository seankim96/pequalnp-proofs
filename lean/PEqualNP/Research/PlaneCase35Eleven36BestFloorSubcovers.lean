import Mathlib.Tactic.Tauto

namespace PEqualNP.Research

private def donors : List (List Nat) := [
  [45], [46], [48], [28], [12], [28],
  [45], [36], [46], [48], [28], [52],
  [12], [36], [44], [45], [46], [48],
  [28], [12], [45], [46], [48], [28],
  [12], [45], [46], [48], [28], [12],
  [2], [2], [2, 45], [36], [46], [14],
  [2, 48], [14], [52], [2, 6, 12], [36], [44],
  [2], [35], [48], [28], [12], [48],
  [28], [52], [12], [44], [48], [28],
  [12], [48], [28], [12], [2, 48], [14],
  [52], [2, 6, 12], [44], [27], [16], [14],
  [12], [20], [8], [8], [27], [20],
  [20], [8, 19], [8, 19], [27], [27], [27],
  [20], [2], [2], [27], [27], [27],
  [37], [38], [38], [7], [7], [7],
  [39], [40], [40], [8], [8], [9],
  [9], [9], [10], [26], [47], [10],
  [10], [41], [42], [42], [43], [41],
  [10], [9], [8], [39], [23], [23],
  [7], [37], [23], [23], [37], [9],
  [8], [9], [8], [10], [22], [22],
  [24], [24], [40], [51], [32], [32],
  [6], [18], [36], [36], [41], [18],
  [49], [2], [34], [33], [7], [7],
  [21], [33], [28], [2], [27], [27],
  [6], [27], [27], [5], [5, 31], [5, 31],
  [5, 31], [38], [3], [3], [3], [19],
  [7], [10], [42], [30], [29], [30],
  [29], [36], [31], [36], [2, 6], [2, 6],
  [2, 6], [5, 6], [5], [2, 5, 6], [5], [5, 31],
  [5, 31], [5], [35], [50], [50], [4],
  [4], [4, 50], [4, 20], [4], [4, 20], [4, 20],
  [4], [26], [17], [34], [47], [47],
  [16], [13], [17], [52], [52], [8],
  [25], [8, 19], [8, 19], [52], [52], [47],
  [1], [1], [26], [1], [1], [29],
  [1], [1], [25], [1], [44], [15],
  [11], [44], [15], [13], [11], [21],
  [3], [3], [3], [3], [44], [44],
  [3]]

private def required : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]

private def alternatives : List (List Nat) := [
  []]

private def reduced : List (List Nat) := [
  ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem PlaneCase35Eleven36BestFloorSubcovers :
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
