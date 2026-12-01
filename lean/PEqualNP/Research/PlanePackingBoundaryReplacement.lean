import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Research

theorem PlanePackingBoundaryReplacement :
    ∀ {n : Nat} (R : Fin n → Fin n → Prop) (w : Fin n → Nat)
      (A E K : Finset (Fin n)), Disjoint A E → K ⊆ A →
      let fits := fun (S : Finset (Fin n)) => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b
      let cross := fun (X Y : Finset (Fin n)) =>
        ∀ x ∈ X, ∀ y ∈ Y, R x y ∧ R y x
      (∀ X ⊆ A, ∀ Y ⊆ E, fits X → fits Y → cross X Y →
        ∃ Z ⊆ K, fits Z ∧ cross Z Y ∧ Z.card = X.card ∧
          (∑ z ∈ Z, w z) = ∑ x ∈ X, w x) →
      ∀ S ⊆ A ∪ E, fits S →
        ∃ T ⊆ K ∪ E, fits T ∧ T ∩ E = S ∩ E ∧ T.card = S.card ∧
          (∑ t ∈ T, w t) = ∑ s ∈ S, w s := by
  intro n R w A E K disj ka fits cross replace S hs hc
  let X := S ∩ A
  let Y := S ∩ E
  have xa : X ⊆ A := Finset.inter_subset_right
  have ye : Y ⊆ E := Finset.inter_subset_right
  have xs : X ⊆ S := Finset.inter_subset_left
  have ys : Y ⊆ S := Finset.inter_subset_left
  have d := disj.mono xa ye
  have eq : X ∪ Y = S := by
    ext i
    simp only [X, Y, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases Finset.mem_union.mp (hs h) with a | b
      · exact Or.inl ⟨h, a⟩
      · exact Or.inr ⟨h, b⟩
  have hy : fits Y := fun a h b j => hc a (ys h) b (ys j)
  have hxy : cross X Y := by
    intro a ha b hb
    have ne : a ≠ b := fun e => Finset.disjoint_left.mp d ha (e.symm ▸ hb)
    exact ⟨hc a (xs ha) b (ys hb) ne, hc b (ys hb) a (xs ha) ne.symm⟩
  obtain ⟨Z, zk, hz, hzy, hcard, hsum⟩ :=
    replace X xa Y ye (fun a h b j => hc a (xs h) b (xs j)) hy hxy
  have dz := disj.mono (zk.trans ka) ye
  refine ⟨Z ∪ Y, Finset.union_subset_union zk ye, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb ne
    rcases Finset.mem_union.mp ha with h | h <;> rcases Finset.mem_union.mp hb with j | j
    · exact hz a h b j ne
    · exact (hzy a h b j).1
    · exact (hzy b j a h).2
    · exact hy a h b j ne
  · ext i
    constructor
    · intro h
      obtain ⟨hu, he⟩ := Finset.mem_inter.mp h
      rcases Finset.mem_union.mp hu with z | y
      · exact (Finset.disjoint_left.mp disj (ka (zk z)) he).elim
      · exact y
    · intro h
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right Z h, (Finset.mem_inter.mp h).2⟩
  · rw [Finset.card_union_of_disjoint dz, hcard, ← Finset.card_union_of_disjoint d, eq]
  · rw [Finset.sum_union dz, hsum, ← Finset.sum_union d, eq]

end PEqualNP.Research
