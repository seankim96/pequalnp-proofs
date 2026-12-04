import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Case 35, second OR rank 71, third rank 2181. The constants are input
signatures on 46 wires. Row extraction is replayed in the fork ledger. -/
namespace PEqualNP.Research.PlaneCase35Rank71Packing.Core

def impossible (ps ns : List Nat) (k : Nat) :=
  ¬ ∃ terms : Fin k → List Nat,
    (∀ p ∈ ps, ∃ c, (terms c).all (fun i => p.testBit i) = true) ∧
    ∀ n ∈ ns, ∀ c, (terms c).all (fun i => n.testBit i) = false

private theorem packed (ps ns : List Nat) (k : Nat) (len : k < ps.length)
    (cert : ∀ i j : Fin ps.length, i ≠ j → ∃ n ∈ ns,
      (ps[i] &&& ps[j]) &&& n = ps[i] &&& ps[j]) : impossible ps ns k := by
  classical
  rintro ⟨terms,yes,no⟩
  let c := fun i : Fin ps.length => Classical.choose (yes ps[i] (List.getElem_mem _))
  have inj : Function.Injective c := by
    intro i j eq
    by_contra ne
    obtain ⟨n,hn,h⟩ := cert i j ne
    have a := Classical.choose_spec (yes ps[i] (List.getElem_mem _))
    have b := Classical.choose_spec (yes ps[j] (List.getElem_mem _))
    change (terms (c i)).all _ = true at a
    change (terms (c j)).all _ = true at b
    rw [← eq] at b
    have on : (terms (c i)).all (fun t => n.testBit t) = true := by
      apply List.all_eq_true.mpr
      intro t ht
      have hb := congrArg (fun v : Nat => v.testBit t) h
      simp [Nat.testBit_and] at hb
      exact hb (List.all_eq_true.mp a t ht) (List.all_eq_true.mp b t ht)
    simp [no n hn] at on
  have bound := Fintype.card_le_of_injective c inj
  simp at bound
  omega
def p0 : List Nat := [33558528, 38482923753472, 35184380479488, 4198400, 35184374188032, 3298535932160, 3298670149640, 2748913811968, 4295229504, 25288768487552, 2748779200544, 69632, 35184372123648, 3298535932928, 2748779200528, 4294983684, 67125250, 2281710080]
def n0 : List Nat := [39037093173824]
def p1 : List Nat := [33558528, 3307208704002, 4303355968, 4198400, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 25288768487552, 69632, 35184372123648, 2748779200544, 3298670149640, 8817567891460, 67125250, 2281710080]
def n1 : List Nat := [12666866405954]
def p2 : List Nat := [38688260100, 38482923751424, 35184380479488, 138412544, 35184374188032, 3298535932928, 3298535932160, 2748913811968, 67371010, 2748779200544, 25288768487552, 69632, 4295032896, 2748779200528, 3298670149640, 35184372123648, 4294983684, 2281710080]
def n2 : List Nat := [39037697198598]
def p3 : List Nat := [33558528, 38482923753472, 35184380479488, 4198400, 35184374188032, 3298535932160, 2748913811968, 4295229504, 25288768487552, 69632, 4295032896, 35184372123648, 2748779200544, 3298670149640, 8817567891460, 3298535932928, 2748779200528, 4294983684, 67125250]
def n3 : List Nat := [39037093173824, 12666866405954, 39037697198598]
end PEqualNP.Research.PlaneCase35Rank71Packing.Core
open PEqualNP.Research.PlaneCase35Rank71Packing.Core in
theorem PEqualNP.Research.PlaneCase35Rank71Packing :
impossible p0 n0 17 ∧
  impossible p1 n1 17 ∧
  impossible p2 n2 17 ∧
  impossible p3 n3 18 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply packed <;> decide
