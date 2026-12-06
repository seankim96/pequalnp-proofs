import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Finset.Card

/-! Exact clause width for the 52 positive supports and negative row 41
of the 46-wire bank at Case 35 ranks (14,466,2507). -/
theorem PEqualNP.Research.PlaneCase35R466PivotWidth :
  ∀ cap : ℕ,
    let pos : List (Finset ℕ) := [{0, 13, 26, 30, 44, 45}, {1, 13, 26, 30, 45}, {3, 13, 27, 31, 45}, {9, 13, 27, 31, 45}, {1, 14, 26}, {2, 14, 32}, {4, 14}, {10, 14}, {2, 15, 32, 34}, {3, 15, 27, 28}, {5, 15}, {11, 15}, {3, 16, 27}, {4, 16}, {6, 16, 32}, {12, 16}, {0, 17, 26, 29, 36, 39, 41, 43, 44}, {4, 17, 39, 41}, {5, 17, 39, 41}, {7, 17, 39, 41, 42, 45}, {1, 18, 26}, {5, 18}, {6, 18, 32}, {8, 18}, {2, 19, 32, 39, 41}, {6, 19, 32, 39, 41}, {7, 19, 39, 41, 42, 45}, {9, 19, 27, 39, 41}, {3, 20, 27, 40, 41}, {7, 20, 40, 41, 42, 45}, {8, 20, 40, 41}, {10, 20, 40, 41}, {4, 21}, {8, 21}, {9, 21, 27}, {11, 21}, {5, 22, 44}, {9, 22, 27, 44}, {10, 22, 44}, {12, 22, 44}, {0, 23, 26, 37, 43, 44}, {6, 23, 32}, {10, 23}, {11, 23}, {1, 24, 26, 33, 40, 41}, {7, 24, 40, 41, 42, 45}, {11, 24, 40, 41}, {12, 24, 40, 41}, {0, 25, 26, 38, 44}, {2, 25, 32, 35}, {8, 25}, {12, 25}]
    let neg : Finset ℕ := {0, 6, 9, 12, 14, 15, 20, 26, 27, 28, 32, 34, 40, 41, 44}
    (∃ c : Finset ℕ, c.card ≤ cap ∧ Disjoint c neg ∧
      ∀ p ∈ pos, (p ∩ c).Nonempty) ↔ 17 ≤ cap := by
  intro cap pos neg
  let blocks : Finset (Finset ℕ) := {{1}, {2}, {3}, {4}, {5}, {8}, {10}, {11}, {16}, {18}, {21}, {22}, {23}, {24}, {25}, {19, 39}, {13, 30, 45}}
  have sizes : blocks.card = 17 := by decide
  have origin : ∀ e ∈ blocks, ∃ p ∈ pos, p \ neg = e := by decide
  have separate : ∀ e ∈ blocks, ∀ f ∈ blocks, e = f ∨ Disjoint e f := by decide
  constructor
  · rintro ⟨c, budget, avoids, accepts⟩
    have hit (e : blocks) : ∃ i : c, i.val ∈ e.val := by
      obtain ⟨p, hp, diff⟩ := origin e.val e.property
      obtain ⟨i, hi⟩ := accepts p hp
      obtain ⟨ip, ic⟩ := Finset.mem_inter.mp hi
      refine ⟨⟨i, ic⟩, ?_⟩
      rw [← diff]
      exact Finset.mem_sdiff.mpr ⟨ip, Finset.disjoint_left.mp avoids ic⟩
    let pick := fun e => (hit e).choose
    have inj : Function.Injective pick := by
      intro e f eq
      rcases separate e.val e.property f.val f.property with same | disj
      · exact Subtype.ext same
      · have h : (pick e).val ∈ e.val := (hit e).choose_spec
        rw [eq] at h
        exact (Finset.disjoint_left.mp disj h (hit f).choose_spec).elim
    rw [← sizes]
    exact (Finset.card_le_card_of_injective inj).trans budget
  · intro h
    let c : Finset ℕ := {1, 2, 3, 4, 5, 8, 10, 11, 16, 18, 21, 22, 23, 24, 25, 39, 45}
    exact ⟨c, (show c.card = 17 by decide) ▸ h, by decide, by decide⟩
