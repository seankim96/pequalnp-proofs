import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! A 19-term lower bound on a projected 45-wire bank for case 35,
    first-OR grant 1479 and its first ranked second OR. -/
namespace PEqualNP.Research.PlaneCase35Grant1479Packing.Core
def flags : List Nat := [17592253169666, 4294983684, 16400, 21474869252, 402685960, 34816, 134283272, 65552, 4295032896, 69632, 20410288701441, 20340965244944, 17592253415426, 4295229504, 262400, 20341099856384, 20890856194056, 20890721976576, 2097168]
def pivots : List Nat := [21462959428162, 21445511154182, 29691331232073, 29691331477533]
def accepts (fs : List Nat) (x : Nat) : Bool := fs.all (fun j => x.testBit j)
private theorem collisions : ∀ i j : Fin 19, i ≠ j →
    pivots.any (fun n =>
      let common := flags.getD i.val 0 &&& flags.getD j.val 0
      decide (common &&& n = common)) = true := by decide
end PEqualNP.Research.PlaneCase35Grant1479Packing.Core
open PEqualNP.Research.PlaneCase35Grant1479Packing.Core in
theorem PEqualNP.Research.PlaneCase35Grant1479Packing : ∀ (m : Nat) (terms : Fin m → List Nat),
  (∀ i : Fin 19, ∃ c, accepts (terms c) (flags.getD i.val 0) = true) →
  (∀ c n, n ∈ pivots → accepts (terms c) n = false) → 19 ≤ m := by
  intro m terms covers rejects
  classical
  choose tag hit using covers
  have hinj : Function.Injective tag := by
    intro i j eq
    by_contra distinct
    obtain ⟨n,hn,hs⟩ := List.any_eq_true.mp (collisions i j distinct)
    have bits := of_decide_eq_true hs
    have hj := hit j
    rw [← eq] at hj
    have hntrue : accepts (terms (tag i)) n = true := by
      apply List.all_eq_true.mpr
      intro b hb
      have hi' := List.all_eq_true.mp (hit i) b hb
      have hj' := List.all_eq_true.mp hj b hb
      have he := congrArg (fun a : Nat => a.testBit b) bits
      simpa only [Nat.testBit_and,hi',hj',Bool.true_and] using he
    simp [rejects (tag i) n hn] at hntrue
  simpa using Fintype.card_le_of_injective tag hinj
