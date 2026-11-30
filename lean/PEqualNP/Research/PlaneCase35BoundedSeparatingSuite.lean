import Mathlib.Data.Finset.Card

theorem PEqualNP.Research.PlaneCase35BoundedSeparatingSuite :
    ∀ (n : Nat) (before after : List (Finset (Fin n))) (budget : Nat),
    let hits := fun (S : Finset (Fin n)) (A : List (Finset (Fin n))) =>
      ∀ a ∈ A, ∃ r ∈ S, r ∈ a
    ((∃ S : Finset (Fin n), S.card ≤ budget ∧ hits S before ∧ ¬ hits S after) ↔
      ∃ b ∈ after, ∃ S : Finset (Fin n), S.card ≤ budget ∧
        ∀ a ∈ before, ∃ r ∈ S, r ∈ a \ b) ∧
    ((∀ S : Finset (Fin n), S.card ≤ before.length → hits S before → hits S after) ↔
      ∀ b ∈ after, ∃ a ∈ before, a ⊆ b) := by
  intro n before after budget hits
  classical
  constructor
  · constructor
    · rintro ⟨S, small, old, bad⟩
      change ¬ (∀ b ∈ after, ∃ r ∈ S, r ∈ b) at bad
      push Not at bad
      obtain ⟨b, hb, misses⟩ := bad
      refine ⟨b, hb, S, small, ?_⟩
      intro a ha
      obtain ⟨r, hr, ra⟩ := old a ha
      exact ⟨r, hr, Finset.mem_sdiff.mpr ⟨ra, misses r hr⟩⟩
    · rintro ⟨b, hb, S, small, old⟩
      refine ⟨S \ b, (Finset.card_le_card Finset.sdiff_subset).trans small, ?_, ?_⟩
      · intro a ha
        obtain ⟨r, hr, diff⟩ := old a ha
        obtain ⟨ra, rb⟩ := Finset.mem_sdiff.mp diff
        exact ⟨r, Finset.mem_sdiff.mpr ⟨hr, rb⟩, ra⟩
      · intro ok
        obtain ⟨r, hr, rb⟩ := ok b hb
        exact (Finset.mem_sdiff.mp hr).2 rb
  · constructor
    · intro sufficient b hb
      by_contra bad
      push Not at bad
      have build (xs : List (Finset (Fin n))) (off : ∀ a ∈ xs, ¬ a ⊆ b) :
          ∃ S : Finset (Fin n), S.card ≤ xs.length ∧ hits S xs ∧ ∀ r ∈ S, r ∉ b := by
        induction xs with
        | nil => exact ⟨∅, by simp, by simp [hits], by simp⟩
        | cons a rest ih =>
          obtain ⟨r, ra, rb⟩ := Finset.not_subset.mp (off a (by simp))
          obtain ⟨S, small, old, avoids⟩ := ih (fun x hx => off x (List.mem_cons_of_mem _ hx))
          refine ⟨insert r S, ?_, ?_, ?_⟩
          · simpa only [List.length_cons] using (Finset.card_insert_le r S).trans (Nat.succ_le_succ small)
          · intro x hx
            rcases List.mem_cons.mp hx with eq | mem
            · exact ⟨r, Finset.mem_insert_self _ _, eq.symm ▸ ra⟩
            · obtain ⟨t, ht, tx⟩ := old x mem
              exact ⟨t, Finset.mem_insert_of_mem ht, tx⟩
          · intro t ht
            rcases Finset.mem_insert.mp ht with eq | mem
            · exact eq ▸ rb
            · exact avoids t mem
      obtain ⟨S, small, old, avoids⟩ := build before bad
      obtain ⟨r, hr, rb⟩ := sufficient S small old b hb
      exact avoids r hr rb
    · intro contained S _ old b hb
      obtain ⟨a, ha, sub⟩ := contained b hb
      obtain ⟨r, hr, ra⟩ := old a ha
      exact ⟨r, hr, sub ra⟩
