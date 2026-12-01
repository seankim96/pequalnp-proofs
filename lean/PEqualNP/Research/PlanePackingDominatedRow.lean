import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Research

theorem PlanePackingDominatedRow :
    ∀ {n : Nat} (R : Fin n → Fin n → Prop) (sym : ∀ a b, R a b → R b a)
      (w : Fin n → Nat) (live : Finset (Fin n)) (u v : Fin n),
      u ≠ v → v ∈ live → ¬ R u v → w u ≤ w v →
      (∀ x ∈ live, R u x → R v x) →
      ∀ S ⊆ live, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b) →
      ∃ T ⊆ live.erase u, T.card = S.card ∧
        (∑ a ∈ S, w a) ≤ (∑ a ∈ T, w a) ∧
        (∀ a ∈ T, ∀ b ∈ T, a ≠ b → R a b) := by
  intro n R sym w live u v ne hv apart weight replace S hs clique
  by_cases hu : u ∈ S
  · have absent : v ∉ S := fun h => apart (clique u hu v h ne)
    have fresh : v ∉ S.erase u := fun h => absent (Finset.mem_of_mem_erase h)
    refine ⟨insert v (S.erase u), Finset.insert_subset (Finset.mem_erase.mpr ⟨ne.symm, hv⟩) ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hxu, h⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨hxu, hs h⟩
    · rw [Finset.card_insert_of_notMem fresh, Finset.card_erase_of_mem hu]
      have := Finset.card_pos.mpr ⟨u, hu⟩
      omega
    · rw [Finset.sum_insert fresh, ← Finset.sum_erase_add _ _ hu]
      omega
    · have connected (x) (hx : x ∈ S.erase u) : R v x := by
        obtain ⟨hxu, h⟩ := Finset.mem_erase.mp hx
        exact replace x (hs h) (clique u hu x h hxu.symm)
      intro a ha b hb diff
      rcases Finset.mem_insert.mp ha with hav | haS
      · rcases Finset.mem_insert.mp hb with hbv | hbS
        · exact (diff (hav.trans hbv.symm)).elim
        · exact hav.symm ▸ connected b hbS
      · rcases Finset.mem_insert.mp hb with hbv | hbS
        · exact hbv.symm ▸ sym _ _ (connected a haS)
        · exact clique a (Finset.mem_of_mem_erase haS) b (Finset.mem_of_mem_erase hbS) diff
  · exact ⟨S, fun x hx => Finset.mem_erase.mpr ⟨fun eq => hu (eq ▸ hx), hs hx⟩, rfl, le_rfl, clique⟩

end PEqualNP.Research
