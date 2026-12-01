import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Research

theorem PlanePackingExactDeletion :
    ∀ {n : Nat} (R : Fin n → Fin n → Prop) (w : Fin n → Nat)
      (live : Finset (Fin n)) (v : Fin n), v ∈ live →
      let rest := live.erase v
      let fits := fun (S : Finset (Fin n)) => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b
      let has := fun (P : Finset (Fin n)) (k z : Nat) =>
        ∃ S ⊆ P, fits S ∧ S.card = k ∧ (∑ a ∈ S, w a) = z
      (∀ k z, has live k z ↔ has rest k z) ↔
        (∀ S ⊆ rest, fits S → (∀ a ∈ S, R v a ∧ R a v) →
          has rest (S.card + 1) (w v + ∑ a ∈ S, w a)) := by
  intro n R w live v hv rest fits has
  have sub : rest ⊆ live := Finset.erase_subset _ _
  constructor
  · intro same S hs hc hn
    have fresh : v ∉ S := fun h => (Finset.mem_erase.mp (hs h)).1 rfl
    apply (same _ _).1
    refine ⟨insert v S, Finset.insert_subset hv (hs.trans sub), ?_,
      Finset.card_insert_of_notMem fresh, Finset.sum_insert fresh⟩
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with hav | haS
    · rcases Finset.mem_insert.mp hb with hbv | hbS
      · exact (ne (hav.trans hbv.symm)).elim
      · exact hav.symm ▸ (hn b hbS).1
    · rcases Finset.mem_insert.mp hb with hbv | hbS
      · exact hbv.symm ▸ (hn a haS).2
      · exact hc a haS b hbS ne
  · intro replace k z
    constructor
    · rintro ⟨S, hs, hc, rfl, rfl⟩
      by_cases mem : v ∈ S
      · have smaller : S.erase v ⊆ rest := by
          intro a ha
          obtain ⟨h, hS⟩ := Finset.mem_erase.mp ha
          exact Finset.mem_erase.mpr ⟨h, hs hS⟩
        have res := replace (S.erase v) smaller
          (fun a ha b hb => hc a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
          (fun a ha => ⟨hc v mem a (Finset.mem_of_mem_erase ha) (Finset.mem_erase.mp ha).1.symm,
            hc a (Finset.mem_of_mem_erase ha) v mem (Finset.mem_erase.mp ha).1⟩)
        have hcard : (S.erase v).card + 1 = S.card := by
          rw [Finset.card_erase_of_mem mem]
          have := Finset.card_pos.mpr ⟨v, mem⟩
          omega
        rwa [hcard, Nat.add_comm (w v), Finset.sum_erase_add _ _ mem] at res
      · exact ⟨S, fun a ha => Finset.mem_erase.mpr ⟨fun eq => mem (eq ▸ ha), hs ha⟩,
          hc, rfl, rfl⟩
    · rintro ⟨S, hs, hc, hk, hz⟩
      exact ⟨S, hs.trans sub, hc, hk, hz⟩

end PEqualNP.Research
