import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The sum of the unused dual capacity of selected clauses is an additional
lower bound on their excess cost. In particular, every clause in an exact
primal-dual optimum must have zero slack. -/
theorem PEqualNP.Research.PlaneClauseCoverSlack :
  ∀ {R C : Type} (rows : Finset R) (clauses : Finset C)
    (rejects : C → R → Bool) (price : R → ℕ) (cost : C → ℕ) (scale : ℕ),
    let charge := fun c => ∑ r ∈ rows, if rejects c r then price r else 0
    (∀ r ∈ rows, ∃ c ∈ clauses, rejects c r = true) →
    (∀ c ∈ clauses, charge c ≤ scale * cost c) →
    (∑ r ∈ rows, price r) + (∑ c ∈ clauses, (scale * cost c - charge c)) ≤
      scale * ∑ c ∈ clauses, cost c := by
  intro R C rows clauses rejects price cost scale charge cover feasible
  classical
  have total : (∑ r ∈ rows, price r) ≤ ∑ c ∈ clauses, charge c := by
    unfold charge
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨c, hc, hit⟩ := cover r hr
    have h := Finset.single_le_sum (f := fun k => if rejects k r then price r else 0)
      (fun k _ => Nat.zero_le _) hc
    simpa only [hit, if_true] using h
  calc
    _ ≤ (∑ c ∈ clauses, charge c) + (∑ c ∈ clauses, (scale * cost c - charge c)) :=
      Nat.add_le_add_right total _
    _ = ∑ c ∈ clauses, scale * cost c := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      have := feasible c hc
      omega
    _ = _ := (Finset.mul_sum ..).symm
