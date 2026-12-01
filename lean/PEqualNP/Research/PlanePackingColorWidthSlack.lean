import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

namespace PEqualNP.Research

theorem PlanePackingColorWidthSlack :
    ∀ {k m : Nat} (color : Fin k → Fin m) (width : Fin k → Nat)
      (cap : Fin m → Nat) (t : Nat), Function.Injective color →
      (∀ i, width i ≤ cap (color i)) →
      let unused := Finset.univ \ Finset.univ.image color
      (∑ i, width i) + (∑ i, (cap (color i) - width i)) +
        (∑ i, (t - cap (color i))) + (∑ c ∈ unused, (cap c - t)) =
        k * t + ∑ c, (cap c - t) := by
  intro k m color width cap t inj localBound unused
  let excess := fun c => cap c - t
  have hit : (∑ c ∈ Finset.univ.image color, excess c) = ∑ i, excess (color i) :=
    Finset.sum_image (fun _ _ _ _ eq => inj eq)
  have partition := Finset.sum_sdiff (f := excess) (Finset.subset_univ (Finset.univ.image color))
  rw [hit] at partition
  change (∑ c ∈ unused, excess c) + (∑ i, excess (color i)) = _ at partition
  have point (i) : width i + (cap (color i) - width i) + (t - cap (color i)) =
      t + excess (color i) := by
    have h := localBound i
    dsimp [excess]
    omega
  have balance := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => point i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id] at balance
  change _ + (∑ c ∈ unused, excess c) = k * t + ∑ c, excess c
  omega

end PEqualNP.Research
