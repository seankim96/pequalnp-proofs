import Mathlib.Order.PiLex
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.ByContra

namespace PEqualNP.Research

/-- The list-color SAT encoding for residual receiver graphs is exact after folding
rows, pinning an initial clique, and imposing color precedence on the remaining rows.
A model may mark several colors on a row. -/
theorem PlaneReceiverColorPrecedence :
∀ {R : Type} {n k p : Nat} (edge : R → R → Prop)
    (row : Fin n → R) (fold : R → Fin n),
    (∀ a b, edge a b → edge (row (fold a)) (row (fold b))) →
    (∀ i j : Fin n, i < j → j.val < p → edge (row i) (row j)) →
    ((∃ color : R → Fin k, ∀ a b, edge a b → color a ≠ color b) ↔
      ∃ pick : Fin n → Fin k → Prop,
        (∀ i, ∃ c, pick i c) ∧
        (∀ i j c, edge (row i) (row j) → pick i c → ¬ pick j c) ∧
        (∀ i c, i.val < p → pick i c → c.val = i.val) ∧
        (∀ j c d, pick j c → p ≤ d.val → d < c → ∃ i, i < j ∧ pick i d)) := by
  classical
  intro R n k p edge row fold maps clique
  constructor
  · rintro ⟨original, proper⟩
    let good (f : Fin n → Fin k) := ∀ i j, edge (row i) (row j) → f i ≠ f j
    let palette := (Finset.univ.filter good).image toLex
    have seed : good (original ∘ row) := fun i j => proper (row i) (row j)
    have mem {f : Fin n → Fin k} (h : good f) : toLex f ∈ palette := by
      exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    have inhabited : palette.Nonempty := ⟨_, mem seed⟩
    let f := ofLex (palette.min' inhabited)
    have hf : good f := by
      obtain ⟨g, hg, eq⟩ := Finset.mem_image.mp (palette.min'_mem inhabited)
      have same : g = f := congrArg ofLex eq
      exact same ▸ (Finset.mem_filter.mp hg).2
    have precedes (j : Fin n) (d : Fin k) (lt : d < f j) :
        ∃ i, i < j ∧ f i = d := by
      by_contra absent
      let hits := Finset.univ.filter (fun i => f i = f j)
      have jm : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      let a := hits.min' ⟨_,jm⟩
      have aj : a ≤ j := hits.min'_le _ jm
      have ha : f a = f j := (Finset.mem_filter.mp (hits.min'_mem _)).2
      let g := Equiv.swap d (f j) ∘ f
      have hg : good g := fun i l e eq => hf i l e ((Equiv.swap d (f j)).injective eq)
      have decrease : toLex g < toLex f := by
        refine ⟨a, ?_, ?_⟩
        · intro i hi
          have x : f i ≠ d := fun e => absent ⟨i,lt_of_lt_of_le hi aj,e⟩
          have y : f i ≠ f j := fun e => (not_le_of_gt hi)
            (hits.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
          exact Equiv.swap_apply_of_ne_of_ne x y
        · simpa [g, ha] using lt
      exact (not_lt_of_ge (palette.min'_le _ (mem hg))) decrease
    have pinned (i : Fin n) (hi : i.val < p) : (f i).val = i.val := by
      induction i using (inferInstance : WellFoundedLT (Fin n)).induction
      rename_i i ih
      apply le_antisymm
      · by_contra! too
        let d : Fin k := ⟨i.val, lt_trans too (f i).isLt⟩
        obtain ⟨j,hj,eq⟩ := precedes i d too
        have prev := ih j hj (lt_trans hj hi)
        have equal := congrArg Fin.val eq
        change (f j).val = i.val at equal
        omega
      · by_contra! small
        let j : Fin n := ⟨(f i).val, lt_trans small i.isLt⟩
        have hji : j < i := small
        have prev := ih j hji (lt_trans small hi)
        exact hf j i (clique j i hji hi) (Fin.ext prev)
    refine ⟨fun i c => f i = c, fun i => ⟨f i,rfl⟩, ?_, ?_, ?_⟩
    · rintro i j c e rfl h
      exact hf i j e h.symm
    · rintro i c hi rfl
      exact pinned i hi
    · rintro j c d rfl _ hd
      exact precedes j d hd
  · rintro ⟨pick, nonempty, disjoint, _, _⟩
    choose color selected using nonempty
    refine ⟨color ∘ fold, ?_⟩
    intro a b ab same
    change color (fold a) = color (fold b) at same
    exact disjoint _ _ _ (maps _ _ ab) (selected _) (same.symm ▸ selected (fold b))

end PEqualNP.Research
