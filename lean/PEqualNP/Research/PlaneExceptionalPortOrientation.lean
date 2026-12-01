import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Research

theorem PlaneExceptionalPortOrientation :
    ∀ {n : Nat} (R : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∀ x, R x x = false) → (∀ x y, R x y = R y x) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y = true → R x z = true → y = z) →
    ∃ side : Fin n → Bool,
      (∀ x ∈ S, side x = true ↔ ∃ y ∈ S, y < x ∧ R x y = true) ∧
      (∀ x ∈ S, ∀ y ∈ S, R x y = true → side x ≠ side y) ∧
      (∀ x ∈ S, side x = true → ∃! y, y ∈ S ∧ side y = false ∧ R x y = true) := by
  classical
  intro n R S irr sym unique
  let side (x : Fin n) := decide (∃ y ∈ S, y < x ∧ R x y = true)
  have spec (x : Fin n) : side x = true ↔ ∃ y ∈ S, y < x ∧ R x y = true := by
    simp [side]
  have orient (x y : Fin n) (xs : x ∈ S) (ys : y ∈ S) (xy : R x y = true)
      (lt : x < y) : side x = false ∧ side y = true := by
    refine ⟨?_, (spec y).mpr ⟨x, xs, lt, (sym y x).trans xy⟩⟩
    cases hx : side x with
    | false => rfl
    | true =>
      obtain ⟨z, zs, zx, xz⟩ := (spec x).mp hx
      have eq := unique x xs z zs y ys xz xy
      exact (lt_asymm lt (eq ▸ zx)).elim
  have cross (x : Fin n) (xs : x ∈ S) (y : Fin n) (ys : y ∈ S) (xy : R x y = true) :
      side x ≠ side y := by
    rcases lt_trichotomy x y with lt | eq | gt
    · obtain ⟨a, b⟩ := orient x y xs ys xy lt
      simp [a, b]
    · subst y
      simp [irr] at xy
    · obtain ⟨a, b⟩ := orient y x ys xs ((sym y x).trans xy) gt
      simp [a, b]
  refine ⟨side, fun x _ => spec x, cross, ?_⟩
  intro x xs hx
  obtain ⟨y, ys, yx, xy⟩ := (spec x).mp hx
  obtain ⟨hy, _⟩ := orient y x ys xs ((sym y x).trans xy) yx
  exact ⟨y, ⟨ys, hy, xy⟩, fun z hz => unique x xs z hz.1 y ys hz.2.2 xy⟩

end PEqualNP.Research
