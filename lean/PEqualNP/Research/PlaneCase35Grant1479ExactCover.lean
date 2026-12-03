import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! The exact conjunction cover number on all 52 positive rows and four
    tight pivots for the 45-wire bank after grant 1479 and OR(26,41). -/
namespace PEqualNP.Research.PlaneCase35Grant1479ExactCover.Core
def flags : List Nat := [17592253169666, 4294983684, 16400, 21474869252, 402685960, 34816, 134283272, 65552, 4295032896, 69632, 20410288701441, 20340965244944, 17592253415426, 4295229504, 262400, 20890856194056, 20890721976576, 8796231434752, 8796097220608, 20899394748418, 20890737707008, 20890737709056, 17593326903297, 17408, 17729700495361, 32800, 33535104778368, 20345260605444, 2097168, 17867164614657]
def pivots : List Nat := [21462959428162, 21445511154182, 29691331232073, 29691331477533]
def accepts (fs : List Nat) (x : Nat) : Bool := fs.all (fun j => x.testBit j)
def positives : List Nat := [17593326903297, 17593326903298, 2281709576, 2281710080, 17592253169666, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 69632, 20410288701441, 20340965244944, 20340965244960, 33535104778368, 17592253415426, 262176, 4295229504, 262400, 20345260605444, 20345260605504, 33535105171584, 20341099856384, 20890856194056, 34084861509760, 20890721976576, 20890721977344, 2097168, 2097408, 136315392, 2099200, 8796097216544, 8796231434752, 8796097217536, 8796097220608, 17729700495361, 4303355968, 8389632, 8390656, 20899394748418, 34084877238400, 20890737707008, 20890737709056, 17867164614657, 38688260100, 33554688, 33558528]
private theorem collisions : ∀ i j : Fin 30, i ≠ j →
    pivots.any (fun n =>
      let common := flags.getD i.val 0 &&& flags.getD j.val 0
      decide (common &&& n = common)) = true := by decide
private theorem included : ∀ i : Fin 30, flags.getD i.val 0 ∈ positives := by decide
end PEqualNP.Research.PlaneCase35Grant1479ExactCover.Core
open PEqualNP.Research.PlaneCase35Grant1479ExactCover.Core in
theorem PEqualNP.Research.PlaneCase35Grant1479ExactCover : (∀ (m : Nat) (terms : Fin m → List Nat),
    (∀ p ∈ positives, ∃ c, accepts (terms c) p = true) →
    (∀ c n, n ∈ pivots → accepts (terms c) n = false) → 30 ≤ m) ∧
  ∃ terms : List (List Nat), terms.length = 30 ∧
    (∀ p ∈ positives, terms.any (fun fs => accepts fs p) = true) ∧
    (∀ fs ∈ terms, ∀ n ∈ pivots, accepts fs n = false) := by
  constructor
  · intro m terms covers rejects
    classical
    have onFlags (i : Fin 30) := covers _ (included i)
    choose tag hit using onFlags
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
  · exact ⟨[[13], [1, 14], [2, 14], [4, 14], [2, 34], [3, 28], [11, 15], [3, 16], [4, 16], [6, 16], [12, 16], [36], [4, 39], [1, 18], [6, 18], [8, 18], [19], [3, 20], [8, 20], [21], [5], [9, 43], [12, 43], [10], [23], [33], [42], [11, 24], [12, 24], [25]], by decide⟩
