import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A scaled integer dual certificate bounds the cost of every separating
clause family. Rows can be covered repeatedly. Indexing clauses by positions
also permits repeated clauses. -/
theorem PEqualNP.Research.PlaneClauseCoverDual :
  ∀ {R C : Type} (rows : Finset R) (clauses : Finset C)
    (rejects : C → R → Bool) (price : R → ℕ) (cost : C → ℕ) (scale : ℕ),
    (∀ r ∈ rows, ∃ c ∈ clauses, rejects c r = true) →
    (∀ c ∈ clauses, (∑ r ∈ rows, if rejects c r then price r else 0) ≤ scale * cost c) →
    (∑ r ∈ rows, price r) ≤ scale * ∑ c ∈ clauses, cost c := by
  intro R C rows clauses rejects price cost scale cover feasible
  classical
  calc
    _ ≤ ∑ r ∈ rows, ∑ c ∈ clauses, if rejects c r then price r else 0 := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨c, hc, hit⟩ := cover r hr
      have h := Finset.single_le_sum (f := fun k => if rejects k r then price r else 0)
        (fun k _ => Nat.zero_le _) hc
      simpa only [hit, if_true] using h
    _ = ∑ c ∈ clauses, ∑ r ∈ rows, if rejects c r then price r else 0 := Finset.sum_comm
    _ ≤ ∑ c ∈ clauses, scale * cost c := Finset.sum_le_sum feasible
    _ = _ := (Finset.mul_sum ..).symm
