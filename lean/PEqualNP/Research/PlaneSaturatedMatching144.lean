import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace PEqualNP.Research

private def live (c w : Nat) : Prop :=
  (c < 1 ∨ w.testBit 2 = false ∨ w.testBit 0 = true) ∧
  (c < 2 ∨ w.testBit 3 = false ∨ w.testBit 1 = true)

private instance (c w : Nat) : Decidable (live c w) := by unfold live; infer_instance

private def mask (c u v : Nat) : Nat :=
  (if c = 0 then 255 else if c = 1 then 251 else 243) &&&
    (255 - 2^u) &&& (255 - 2^v)

private def ones (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ones w n + (w.testBit n).toNat

private theorem ones_eq (w n : Nat) : (∑ i : Fin n, (w.testBit i.val).toNat) = ones w n := by
  induction n with
  | zero => simp [ones]
  | succ n h => simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, h, ones]

private def domain (c : Nat) : Finset (Fin 256) := Finset.univ.filter (fun w => live c w.val)

set_option maxRecDepth 32768 in
private theorem saturated : (domain 2).card = 144 ∧
    ((domain 2).filter (fun w => w.val.testBit 0)).card = 96 ∧
    ((domain 2).filter (fun w => w.val.testBit 1)).card = 96 := by decide +kernel

private def deficit (c u v w : Nat) : Nat :=
  if live c w then 3 - ones (w &&& mask c u v) 8 else 0

private def total (c u v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total c u v n + deficit c u v n

private theorem total_eq (c u v n : Nat) :
    (∑ w : Fin n, deficit c u v w.val) = total c u v n := by
  induction n with
  | zero => simp [total]
  | succ n h => simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, h, total]

-- Split the finite check so each kernel reduction stays small.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem cap : ∀ (c : Fin 3) (u v : Fin 8),
    (c.val = 2 → 2 ≤ u.val ∧ 2 ≤ v.val) → total c.val u.val v.val 256 ≤ 138 := by
  intro c u
  fin_cases c <;> fin_cases u <;> as_aux_lemma => decide +kernel

/-- On 144 distinct eight-bit signatures, two disjoint implications saturate their
allowed domain and force both parent marginals to 96. Exempting two coordinates
whose parent marginals avoid 96 leaves total charged root weight at least 294.
Bits 2 and 3 are the children of bits 0 and 1 in canonical matching order. -/
theorem PlaneSaturatedMatching144 :
    let allowed := fun (c w : Nat) =>
      (c < 1 ∨ w.testBit 2 = false ∨ w.testBit 0 = true) ∧
      (c < 2 ∨ w.testBit 3 = false ∨ w.testBit 1 = true)
    let charged := fun (c u v : Nat) =>
      (if c = 0 then 255 else if c = 1 then 251 else 243) &&&
        (255 - 2^u) &&& (255 - 2^v)
    ∀ (c : Fin 3) (u v : Fin 8) (S : Finset (Fin 256)), S.card = 144 →
      (∀ w ∈ S, allowed c.val w.val) →
      ((c.val = 2 → ((S.filter (fun w => w.val.testBit 0)).card = 96 ∧
                        (S.filter (fun w => w.val.testBit 1)).card = 96)) ∧
       ((∀ b ∈ [u, v], b.val < 2 → (S.filter (fun w => w.val.testBit b.val)).card ≠ 96) →
        294 ≤ ∑ w ∈ S, ∑ j : Fin 8,
          ((w.val &&& charged c.val u.val v.val).testBit j.val).toNat)) := by
  intro allowed charged c u v S card inside
  have parents (hc : c.val = 2) :
      (S.filter (fun w => w.val.testBit 0)).card = 96 ∧
      (S.filter (fun w => w.val.testBit 1)).card = 96 := by
    have sub : S ⊆ domain 2 := by
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc ▸ inside w hw⟩
    have eq : S = domain 2 := Finset.eq_of_subset_of_card_le sub (by rw [saturated.1, card])
    rw [eq]
    exact saturated.2
  refine ⟨parents, ?_⟩
  intro exclude
  have bound (b : Fin 8) (hb : b ∈ [u, v]) (hc : c.val = 2) : 2 ≤ b.val := by
    by_contra h
    have lt : b.val < 2 := by omega
    have ne := exclude b hb lt
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with e | e
    · rw [e] at ne
      exact ne (parents hc).1
    · rw [e] at ne
      exact ne (parents hc).2
  have budget := cap c u v (fun h => ⟨bound u (by simp) h, bound v (by simp) h⟩)
  let cost := fun w : Fin 256 => ones (w.val &&& mask c.val u.val v.val) 8
  let loss := fun w : Fin 256 => deficit c.val u.val v.val w.val
  have each (w : Fin 256) (hw : w ∈ S) : 3 ≤ cost w + loss w := by
    have ok : live c.val w.val := inside w hw
    simp only [cost, loss, deficit, if_pos ok]
    omega
  have sum := Finset.sum_le_sum (s := S) (fun w hw => each w hw)
  simp only [Finset.sum_const, card, nsmul_eq_mul, Finset.sum_add_distrib] at sum
  have sub : (∑ w ∈ S, loss w) ≤ ∑ w : Fin 256, loss w :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  change _ ≤ ∑ w : Fin 256, deficit c.val u.val v.val w.val at sub
  rw [total_eq] at sub
  simp only [ones_eq]
  change 294 ≤ ∑ w ∈ S, cost w
  omega

end PEqualNP.Research
