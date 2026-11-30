import Mathlib.Data.Fintype.Pigeonhole

theorem PEqualNP.Research.PlaneClauseCountTightness :
    ∀ (m n : Nat) (A : Fin m → Finset (Fin n)), (∀ i, (A i).Nonempty) →
      ((∃ S : Finset (Fin n), S.card < m ∧ ∀ i, ∃ r ∈ S, r ∈ A i) ↔
       ∃ i j : Fin m, i ≠ j ∧ ∃ r, r ∈ A i ∧ r ∈ A j) := by
  intro m n A nonempty
  classical
  constructor
  · rintro ⟨S, small, hits⟩
    choose f mem inside using hits
    let g : Fin m → S := fun i => ⟨f i, mem i⟩
    obtain ⟨i, j, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using small)
    have eq : f i = f j := congrArg Subtype.val same
    exact ⟨i, j, ne, f i, inside i, eq ▸ inside j⟩
  · rintro ⟨i, j, ne, r, ri, rj⟩
    choose f inside using nonempty
    let pick : Fin m → Fin n := fun t => if t = i then r else f t
    let domain := Finset.univ.erase j
    have hi : i ∈ domain := Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩
    have positive : 0 < m := Nat.zero_lt_of_lt i.isLt
    refine ⟨domain.image pick, Finset.card_image_le.trans_lt ?_, ?_⟩
    · simp [domain, Finset.card_erase_of_mem, Finset.mem_univ]
      omega
    · intro t
      by_cases tj : t = j
      · subst t
        exact ⟨r, Finset.mem_image.mpr ⟨i, hi, by simp [pick]⟩, rj⟩
      · refine ⟨pick t, Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨tj, Finset.mem_univ _⟩, rfl⟩, ?_⟩
        by_cases ti : t = i
        · subst t
          simpa [pick] using ri
        · simpa [pick, ti] using inside t
