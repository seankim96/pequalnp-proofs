import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Research

theorem PlanePackingCliqueSplit :
    ∀ {n : Nat} (edge : Fin n → Fin n → Bool) (width : Fin n → Nat)
      (live : Finset (Fin n)) (v : Fin n) (budget : Nat), v ∈ live →
      let fits := fun (S : Finset (Fin n)) =>
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → edge a b = true
      let rest := live.erase v
      let adjacent := rest.filter (fun u => edge v u && edge u v)
      (∀ S ⊆ live, fits S → (∑ u ∈ S, width u) ≤ budget) ↔
        (∀ S ⊆ rest, fits S → (∑ u ∈ S, width u) ≤ budget) ∧
        (∀ S ⊆ adjacent, fits S → width v + (∑ u ∈ S, width u) ≤ budget) := by
  intro n edge width live v budget hv fits rest adjacent
  have apart {S : Finset (Fin n)} (h : S ⊆ adjacent) (u) (hu : u ∈ S) :
      u ≠ v ∧ u ∈ live ∧ edge v u = true ∧ edge u v = true := by
    have ⟨mem, edges⟩ := Finset.mem_filter.mp (h hu)
    have ⟨hne, hl⟩ := Finset.mem_erase.mp mem
    exact ⟨hne, hl, Bool.and_eq_true_iff.mp edges⟩
  constructor
  · intro bound
    refine ⟨fun S hs hc => bound S (hs.trans (Finset.erase_subset _ _)) hc, ?_⟩
    intro S hs hc
    have nv : v ∉ S := fun h => (apart hs v h).1 rfl
    have within : insert v S ⊆ live := Finset.insert_subset hv fun u hu => (apart hs u hu).2.1
    have clique : fits (insert v S) := by
      intro a ha b hb ne
      rcases Finset.mem_insert.mp ha with hav | haS
      · rcases Finset.mem_insert.mp hb with hbv | hbS
        · exact (ne (hav.trans hbv.symm)).elim
        · exact hav.symm ▸ (apart hs _ hbS).2.2.1
      · rcases Finset.mem_insert.mp hb with hbv | hbS
        · exact hbv.symm ▸ (apart hs _ haS).2.2.2
        · exact hc a haS b hbS ne
    simpa only [Finset.sum_insert nv] using bound (insert v S) within clique
  · rintro ⟨withoutV, withV⟩ S hs hc
    by_cases member : v ∈ S
    · have smaller : S.erase v ⊆ adjacent := by
        intro u hu
        obtain ⟨ne, h⟩ := Finset.mem_erase.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne, hs h⟩,
          Bool.and_eq_true_iff.mpr ⟨hc v member u h ne.symm, hc u h v member ne⟩⟩
      have ok : fits (S.erase v) := fun a ha b hb => hc a (Finset.mem_of_mem_erase ha) b
        (Finset.mem_of_mem_erase hb)
      have h := withV _ smaller ok
      rw [Nat.add_comm, Finset.sum_erase_add _ _ member] at h
      exact h
    · exact withoutV S (fun u hu => Finset.mem_erase.mpr ⟨fun eq => member (eq ▸ hu), hs hu⟩) hc

end PEqualNP.Research
