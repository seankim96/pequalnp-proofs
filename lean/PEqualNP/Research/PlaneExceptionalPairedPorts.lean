import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Research

theorem PlaneExceptionalPairedPorts :
    ∀ {n : Nat} (R : Fin n → Fin n → Bool) (w : Fin n → Nat)
      (live : Finset (Fin n)) (u v : Fin n), u ∈ live → v ∈ live →
      u ≠ v → R u v = true → (∀ x, R x x = false) → (∀ x y, R x y = R y x) →
      let fits := fun (S : Finset (Fin n)) =>
        ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y = true → R x z = true → y = z
      let rest := live.filter (fun x => x ≠ u ∧ x ≠ v ∧ R u x = false ∧ R v x = false)
      ∀ q : Nat,
      (∃ S ⊆ live, u ∈ S ∧ v ∈ S ∧ fits S ∧ (∑ x ∈ S, w x) = q) ↔
      (∃ T ⊆ rest, fits T ∧ w u + (w v + ∑ x ∈ T, w x) = q) := by
  intro n R w live u v ul vl ne edge irr sym fits rest q
  have back : R v u = true := (sym v u).trans edge
  constructor
  · rintro ⟨S, sub, us, vs, hs, rfl⟩
    let T := (S.erase u).erase v
    have ts : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have tr : T ⊆ rest := by
      intro x hx
      obtain ⟨xv, h⟩ := Finset.mem_erase.mp hx
      obtain ⟨xu, xs⟩ := Finset.mem_erase.mp h
      refine Finset.mem_filter.mpr ⟨sub xs, xu, xv, ?_, ?_⟩
      · cases e : R u x with
        | false => rfl
        | true => exact (xv (hs u us x xs v vs e edge)).elim
      · cases e : R v x with
        | false => rfl
        | true => exact (xu (hs v vs x xs u us e back)).elim
    refine ⟨T, tr, fun x hx y hy z hz => hs x (ts hx) y (ts hy) z (ts hz), ?_⟩
    have vs' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨ne.symm, vs⟩
    dsimp [T]
    rw [Nat.add_comm (w v), Finset.sum_erase_add _ _ vs',
      Nat.add_comm (w u), Finset.sum_erase_add _ _ us]
  · rintro ⟨T, tr, ht, rfl⟩
    have info (x) (h : x ∈ T) := (Finset.mem_filter.mp (tr h)).2
    have un : u ∉ T := fun h => (info u h).1 rfl
    have vn : v ∉ T := fun h => (info v h).2.1 rfl
    let S := insert u (insert v T)
    have classify (x) (hx : x ∈ S) : x = u ∨ x = v ∨ x ∈ T := by
      simpa only [S, Finset.mem_insert] using hx
    have soleU (x) (hx : x ∈ S) (h : R u x = true) : x = v := by
      rcases classify x hx with rfl | rfl | member
      · simp [irr] at h
      · rfl
      · simp [(info x member).2.2.1] at h
    have soleV (x) (hx : x ∈ S) (h : R v x = true) : x = u := by
      rcases classify x hx with rfl | rfl | member
      · rfl
      · simp [irr] at h
      · simp [(info x member).2.2.2] at h
    refine ⟨S, Finset.insert_subset ul (Finset.insert_subset vl (tr.trans (Finset.filter_subset _ _))),
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_⟩
    · intro x hx y hy z hz xy xz
      rcases classify x hx with rfl | rfl | xt
      · exact (soleU y hy xy).trans (soleU z hz xz).symm
      · exact (soleV y hy xy).trans (soleV z hz xz).symm
      · have stay (a) (ha : a ∈ S) (h : R x a = true) : a ∈ T := by
          rcases classify a ha with eq | eq | member
          · rw [eq, sym x u, (info x xt).2.2.1] at h
            contradiction
          · rw [eq, sym x v, (info x xt).2.2.2] at h
            contradiction
          · exact member
        exact ht x xt y (stay y hy xy) z (stay z hz xz) xy xz
    · dsimp [S]
      rw [Finset.sum_insert (by simpa [ne] using un), Finset.sum_insert vn]

end PEqualNP.Research
