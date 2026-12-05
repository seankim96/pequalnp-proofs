import PEqualNP.Defs.MetaComplexityLgpMono

/-! A factored description of every disjunction accepting the flags and
rejecting pivot 104 on the (14,180,2645) wire bank. Only selected inputs
that are false at the pivot may supply a hit. -/

private theorem shrink (rows mins : List (List (Fin 46))) (keep : Fin 46 → Prop)
    (fromRows : mins.all (fun e => rows.contains e) = true)
    (toRows : rows.all (fun p => mins.any fun e => e.all fun k => p.contains k) = true) :
    (∀ p ∈ rows, ∃ k ∈ p, keep k) ↔ (∀ e ∈ mins, ∃ k ∈ e, keep k) := by
  constructor
  · intro h e he
    exact h e (List.contains_iff_mem.mp (List.all_eq_true.mp fromRows e he))
  · intro h p hp
    obtain ⟨e, he, hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp toRows p hp)
    obtain ⟨k, hk, ht⟩ := h e he
    exact ⟨k, List.contains_iff_mem.mp (List.all_eq_true.mp hs k hk), ht⟩

private theorem hitCons {α : Type} (P : α → Prop) (k : α) (ks : List α) :
    (∃ w ∈ k :: ks, P w) ↔ P k ∨ ∃ w ∈ ks, P w := by
  constructor
  · rintro ⟨w, hw, hp⟩
    rcases List.mem_cons.mp hw with rfl | h
    · exact Or.inl hp
    · exact Or.inr ⟨w, h, hp⟩
  · rintro (hp | ⟨w, hw, hp⟩)
    · exact ⟨k, List.mem_cons_self, hp⟩
    · exact ⟨w, List.mem_cons_of_mem _ hw, hp⟩

private theorem normal (core : List (Fin 46)) (keep : Fin 46 → Prop) :
    (∀ e ∈ core.map (fun k => [k]) ++ [[3,27],[9,27],[15,34],[0,36,43],[13,30,45],[7,42,45]],
      ∃ k ∈ e, keep k) ↔
    (∀ k ∈ core, keep k) ∧
    (keep 27 ∨ keep 3 ∧ keep 9) ∧
    (keep 15 ∨ keep 34) ∧
    (keep 0 ∨ keep 36 ∨ keep 43) ∧
    (keep 45 ∨ (keep 13 ∨ keep 30) ∧ (keep 7 ∨ keep 42)) := by
  have noHit : (∃ k ∈ ([] : List (Fin 46)), keep k) ↔ False := by simp
  have empty : (∀ e ∈ ([] : List (List (Fin 46))), ∃ k ∈ e, keep k) ↔ True := by simp
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons,
    hitCons, noHit, empty, or_false, and_true]
  have left (a b x : Prop) : ((a ∨ x) ∧ (b ∨ x)) ↔ (x ∨ a ∧ b) := by tauto
  have right (a b c d x : Prop) :
      ((a ∨ b ∨ x) ∧ (c ∨ d ∨ x)) ↔ (x ∨ (a ∨ b) ∧ (c ∨ d)) := by tauto
  rw [← @and_assoc (keep 3 ∨ keep 27) (keep 9 ∨ keep 27) _, left, right]

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Research.PlaneCase35R180PrimeClauses :
  let positives : List (List (Fin 46)) := [[0, 13, 26, 30, 45], [1, 13, 26, 30, 45], [3, 13, 27, 31, 45], [9, 13, 27, 31, 45], [1, 14, 26], [2, 14, 32, 44], [4, 14], [10, 14], [2, 15, 32, 34, 44], [3, 15, 27, 28], [5, 15], [11, 15], [3, 16, 27], [4, 16], [6, 16, 32], [12, 16], [0, 17, 26, 29, 36, 39, 41, 43], [4, 17, 39, 41], [5, 17, 39, 41], [7, 17, 39, 41, 42, 45], [1, 18, 26], [5, 18], [6, 18, 32], [8, 18, 44], [2, 19, 32, 39, 41, 44], [6, 19, 32, 39, 41], [7, 19, 39, 41, 42, 45], [9, 19, 27, 39, 41], [3, 20, 27, 40, 41], [7, 20, 40, 41, 42, 45], [8, 20, 40, 41, 44], [10, 20, 40, 41], [4, 21], [8, 21, 44], [9, 21, 27], [11, 21], [5, 22], [9, 22, 27], [10, 22], [12, 22], [0, 23, 26, 37, 43], [6, 23, 32], [10, 23], [11, 23], [1, 24, 26, 33, 40, 41], [7, 24, 40, 41, 42, 45], [11, 24, 40, 41], [12, 24, 40, 41], [0, 25, 26, 38], [2, 25, 32, 35, 44], [8, 25, 44], [12, 25]]
  let allowed : List (Fin 46) := [0, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 35, 36, 37, 38, 42, 43, 45]
  ∀ keep : Fin 46 → Prop,
    (∀ p ∈ positives, ∃ k ∈ p, k ∈ allowed ∧ keep k) ↔
    (∀ k ∈ ([4, 5, 8, 10, 11, 14, 16, 18, 19, 22, 23, 24, 25] : List (Fin 46)), keep k) ∧
    (keep 27 ∨ keep 3 ∧ keep 9) ∧
    (keep 15 ∨ keep 34) ∧
    (keep 0 ∨ keep 36 ∨ keep 43) ∧
    (keep 45 ∨ (keep 13 ∨ keep 30) ∧ (keep 7 ∨ keep 42)) := by
  intro positives allowed keep
  let rows := positives.map (fun p => p.filter allowed.contains)
  let mins : List (List (Fin 46)) := [[4], [5], [8], [10], [11], [14], [16], [18], [19], [22], [23], [24], [25], [3, 27], [9, 27], [15, 34], [0, 36, 43], [13, 30, 45], [7, 42, 45]]
  have h := shrink rows mins keep (by decide) (by decide)
  have filtered : (∀ p ∈ positives, ∃ k ∈ p, k ∈ allowed ∧ keep k) ↔
      (∀ e ∈ rows, ∃ k ∈ e, keep k) := by
    constructor
    · intro hits e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨k, hk, ha, ht⟩ := hits p hp
      exact ⟨k, List.mem_filter.mpr ⟨hk, List.contains_iff_mem.mpr ha⟩, ht⟩
    · intro hits p hp
      obtain ⟨k, hk, ht⟩ := hits _ (List.mem_map_of_mem hp)
      obtain ⟨hm, ha⟩ := List.mem_filter.mp hk
      exact ⟨k, hm, List.contains_iff_mem.mp ha, ht⟩
  rw [filtered, h]
  exact normal [4,5,8,10,11,14,16,18,19,22,23,24,25] keep
