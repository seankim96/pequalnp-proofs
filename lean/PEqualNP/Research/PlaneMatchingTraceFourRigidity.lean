import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

namespace PEqualNP.Research

private def ones (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ones w n + (w.testBit n).toNat

private theorem ones_eq (w n : Nat) : (∑ i : Fin n, (w.testBit i.val).toNat) = ones w n := by
  induction n with
  | zero => simp [ones]
  | succ n h => simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,h,ones]

private def valid (e : Bool) (w : Fin 256) : Prop :=
  e = false ∨ w.val.testBit 2 = false ∨ w.val.testBit 0 = true

private instance (e : Bool) (w : Fin 256) : Decidable (valid e w) := by
  unfold valid
  infer_instance

private def cost (e : Bool) (w : Fin 256) := ones (w.val &&& (if e then 250 else 255)) 8


private def domain (e : Bool) := Finset.univ.filter (valid e)
private def deficit (e : Bool) (w : Fin 256) := 4 - cost e w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem total : ∀ e : Bool, (∑ w ∈ domain e, deficit e w) =
    (if e then 216 else 140) := by decide +kernel

theorem PlaneMatchingTraceFourRigidity :
    let live := fun (e : Bool) (w : Fin 256) =>
      e = false ∨ w.val.testBit 2 = false ∨ w.val.testBit 0 = true
    let weight := fun (e : Bool) (w : Fin 256) =>
      ∑ j : Fin 8, ((w.val &&& (if e then 250 else 255)).testBit j.val).toNat
    ∀ (e : Bool) (S : Finset (Fin 256)), (∀ w ∈ S, live e w) →
      ((∑ w ∈ S, weight e w) + (if e then 216 else 140) =
        4 * S.card + (∑ w ∈ S, (weight e w - 4)) +
          ∑ w ∈ (Finset.univ.filter (live e) \ S), (4 - weight e w)) ∧
      (((∑ w ∈ S, weight e w) + (if e then 216 else 140) = 4 * S.card) ↔
        (∀ w ∈ S, weight e w ≤ 4) ∧ (∀ w, live e w → weight e w < 4 → w ∈ S)) := by
  intro live weight e S validS
  dsimp only [weight, live]
  simp only [ones_eq]
  have sub : S ⊆ domain e := fun w h => Finset.mem_filter.mpr ⟨Finset.mem_univ w, validS w h⟩
  have split := Finset.sum_sdiff (f := deficit e) sub
  rw [total] at split
  have point (w : Fin 256) : cost e w + deficit e w = 4 + (cost e w - 4) := by
    unfold deficit
    omega
  have balance := Finset.sum_congr (s₁ := S) rfl (fun w _ => point w)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at balance
  let excess := ∑ w ∈ S, (cost e w - 4)
  let missing := ∑ w ∈ domain e \ S, deficit e w
  have eqn : (∑ w ∈ S, cost e w) + (if e then 216 else 140) = 4 * S.card + excess + missing := by
    dsimp only [excess, missing]
    rw [Nat.mul_comm 4]
    omega
  refine ⟨eqn, ?_⟩
  change ((∑ w ∈ S, cost e w) + _ = 4 * S.card) ↔
    (∀ w ∈ S, cost e w ≤ 4) ∧ (∀ w, valid e w → cost e w < 4 → w ∈ S)
  constructor
  · intro h
    have hx : excess = 0 := by omega
    have hm : missing = 0 := by omega
    refine ⟨fun w hw => Nat.sub_eq_zero_iff_le.mp (Finset.sum_eq_zero_iff.mp hx w hw), ?_⟩
    intro w hv hl
    by_contra hn
    have hw : w ∈ domain e \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩, hn⟩
    have hz := Finset.sum_eq_zero_iff.mp hm w hw
    change 4 - cost e w = 0 at hz
    omega
  · rintro ⟨upper, allLight⟩
    have hx : excess = 0 := Finset.sum_eq_zero fun w hw => Nat.sub_eq_zero_of_le (upper w hw)
    have hm : missing = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      obtain ⟨member, outside⟩ := Finset.mem_sdiff.mp hw
      exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt fun h => outside (allLight w (Finset.mem_filter.mp member).2 h))
    omega

end PEqualNP.Research
