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

private def light (e : Bool) := Finset.univ.filter (fun w => valid e w ∧ cost e w < 4)
private def plateau (e : Bool) := Finset.univ.filter (fun w => valid e w ∧ cost e w = 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem census : ∀ e : Bool,
    (light e).card = (if e then 126 else 93) ∧
    (plateau e).card = (if e then 45 else 70) ∧
    (∑ w ∈ light e, cost e w) = (if e then 288 else 232) := by decide +kernel

theorem PlaneMatchingTraceFourAttainment :
    let valid := fun (exempt : Bool) (w : Fin 256) =>
      exempt = false ∨ w.val.testBit 2 = false ∨ w.val.testBit 0 = true
    let charge := fun (exempt : Bool) (w : Fin 256) =>
      ∑ j : Fin 8, ((w.val &&& (if exempt then 250 else 255)).testBit j.val).toNat
    ∀ (exempt : Bool) (k : Nat),
      (if exempt then 126 else 93) ≤ k → k ≤ (if exempt then 171 else 163) →
      ∃ S : Finset (Fin 256), S.card = k ∧ (∀ w ∈ S, valid exempt w) ∧
        (∑ w ∈ S, charge exempt w) + (if exempt then 216 else 140) = 4 * k := by
  intro live charge e k lo hi
  obtain ⟨hl, hp, hs⟩ := census e
  have fits : k - (light e).card ≤ (plateau e).card := by
    cases e <;> simp_all <;> omega
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq fits
  have flat (w) (h : w ∈ T) : valid e w ∧ cost e w = 4 :=
    (Finset.mem_filter.mp (hT h)).2
  have low (w) (h : w ∈ light e) : valid e w ∧ cost e w < 4 :=
    (Finset.mem_filter.mp h).2
  have dis : Disjoint (light e) T := Finset.disjoint_left.mpr fun _ hw ht' =>
    ((low _ hw).2.ne (flat _ ht').2)
  have st : (∑ w ∈ T, cost e w) = T.card * 4 := by
    calc
      _ = ∑ _w ∈ T, 4 := Finset.sum_congr rfl fun w h => (flat w h).2
      _ = _ := by simp
  refine ⟨light e ∪ T, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint dis, ht, hl]
    omega
  · intro w h
    exact (Finset.mem_union.mp h).elim (fun a => (low w a).1) (fun a => (flat w a).1)
  · dsimp only [charge]
    simp only [ones_eq]
    change (∑ w ∈ light e ∪ T, cost e w) + _ = _
    rw [Finset.sum_union dis, st, ht, hl, hs]
    cases e <;> simp_all <;> omega

end PEqualNP.Research
