import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Research

theorem PlanePackingJoinProfile :
    ∀ {n : Nat} (R : Fin n → Fin n → Prop) (w : Fin n → Nat)
      (A B : Finset (Fin n)), Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, R a b ∧ R b a) →
      let clique := fun (S : Finset (Fin n)) => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b
      ∀ k z : Nat,
      (∃ S ⊆ A ∪ B, clique S ∧ S.card = k ∧ (∑ a ∈ S, w a) = z) ↔
      ∃ X ⊆ A, ∃ Y ⊆ B, clique X ∧ clique Y ∧ X.card + Y.card = k ∧
        (∑ a ∈ X, w a) + (∑ a ∈ Y, w a) = z := by
  intro n R w A B disj cross clique k z
  constructor
  · rintro ⟨S, hs, hc, hk, hz⟩
    let X := S ∩ A
    let Y := S ∩ B
    have xa : X ⊆ A := Finset.inter_subset_right
    have yb : Y ⊆ B := Finset.inter_subset_right
    have xs : X ⊆ S := Finset.inter_subset_left
    have ys : Y ⊆ S := Finset.inter_subset_left
    have hxy : Disjoint X Y := disj.mono xa yb
    have eq : X ∪ Y = S := by
      ext i
      simp only [X, Y, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases Finset.mem_union.mp (hs h) with a | b
        · exact Or.inl ⟨h, a⟩
        · exact Or.inr ⟨h, b⟩
    refine ⟨X, xa, Y, yb, fun a h b j => hc a (xs h) b (xs j),
      fun a h b j => hc a (ys h) b (ys j), ?_, ?_⟩
    · rw [← Finset.card_union_of_disjoint hxy, eq, hk]
    · rw [← Finset.sum_union hxy, eq, hz]
  · rintro ⟨X, xa, Y, yb, hx, hy, hk, hz⟩
    have d := disj.mono xa yb
    refine ⟨X ∪ Y, Finset.union_subset_union xa yb, ?_, ?_, ?_⟩
    · intro a ha b hb ne
      rcases Finset.mem_union.mp ha with h | h <;> rcases Finset.mem_union.mp hb with j | j
      · exact hx a h b j ne
      · exact (cross a (xa h) b (yb j)).1
      · exact (cross b (xa j) a (yb h)).2
      · exact hy a h b j ne
    · rw [Finset.card_union_of_disjoint d, hk]
    · rw [Finset.sum_union d, hz]

end PEqualNP.Research
