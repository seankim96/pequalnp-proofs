import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

namespace PEqualNP.Research

private def allowed (c w : Nat) :=
  (c < 1 ∨ w.testBit 2 = false ∨ w.testBit 0 = true) ∧
  (c < 2 ∨ w.testBit 3 = false ∨ w.testBit 1 = true)

private instance (c w : Nat) : Decidable (allowed c w) := by unfold allowed; infer_instance

private def rootMask (c d : Nat) : Nat :=
  (if c = 0 then 255 else if c = 1 then 251 else 243) &&&
    (if d < 8 then 255 - 2 ^ d else 255)

private def ones (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ones w n + (w.testBit n).toNat

private theorem ones_eq (w n : Nat) : (∑ i : Fin n, (w.testBit i.val).toNat) = ones w n := by
  induction n with
  | zero => simp [ones]
  | succ n h => simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,h,ones]

private def loss (c d w : Nat) :=
  if allowed c w then 4 - ones (w &&& rootMask c d) 8 else 0

private def total (c d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total c d n + loss c d n

private theorem total_eq (c d n : Nat) : (∑ w : Fin n, loss c d w.val) = total c d n := by
  induction n with
  | zero => simp [total]
  | succ n h => simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,h,total]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem cap : ∀ (c : Fin 3) (d : Fin 9),
    total c.val d.val 256 ≤ if d.val = 8 then 140 else 216 := by decide +kernel

theorem PlaneMatchingTraceFourDeficit :
    let live := fun (c w : Nat) =>
      (c < 1 ∨ w.testBit 2 = false ∨ w.testBit 0 = true) ∧
      (c < 2 ∨ w.testBit 3 = false ∨ w.testBit 1 = true)
    let mask := fun (c d : Nat) =>
      (if c = 0 then 255 else if c = 1 then 251 else 243) &&&
        (if d < 8 then 255 - 2 ^ d else 255)
    ∀ {k : Nat} (c : Fin 3) (d : Fin 9) (f : Fin k → Fin 256),
      Function.Injective f → (∀ i, live c.val (f i).val) →
      4 * k ≤ (∑ i, ∑ j : Fin 8, (((f i).val &&& mask c.val d.val).testBit j.val).toNat) +
        (if d.val = 8 then 140 else 216) := by
  intro live mask k c d f inj ok
  let weight := fun (i : Fin k) => ones ((f i).val &&& rootMask c.val d.val) 8
  have point (i : Fin k) : 4 ≤ weight i + loss c.val d.val (f i).val := by
    have h : allowed c.val (f i).val := ok i
    simp only [loss, ite_eq_left h, weight]
    omega
  have budget := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => point i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_add_distrib] at budget
  have sub : (∑ i, loss c.val d.val (f i).val) ≤ ∑ w : Fin 256, loss c.val d.val w.val := by
    calc
      _ = ∑ w ∈ Finset.univ.image f, loss c.val d.val w.val :=
        (Finset.sum_image (fun _ _ _ _ e => inj e)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [total_eq] at sub
  have numeric := cap c d
  simp only [ones_eq]
  change 4 * k ≤ (∑ i, weight i) + _
  rw [Nat.mul_comm] at budget
  exact budget.trans (Nat.add_le_add_left (sub.trans numeric) _)

end PEqualNP.Research
