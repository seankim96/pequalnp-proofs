import Mathlib.Data.Fintype.Card
import PEqualNP.Defs.MetaComplexityLgpMono

/-! A packing of 44 positive rows for the wire bank after OR choices (14,82,2641).
Any single conjunction covering two anchors would accept one of the listed negative rows. -/
theorem PEqualNP.Research.PlaneCase35Rank2641DnfBound :
  let ps : List Nat := [52777698992129, 35186653798408, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 17592186114048, 29206381723649, 2748779200528, 2748779200544, 42331197800576, 67371010, 262176, 4295229504, 262400, 2753074561028, 2748913811968, 3298670149640, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 17592190242816, 4303355968, 8389632, 8390656, 3307208704002, 3298551662592, 20890737709056, 17867164614657, 38688260100, 33554688]
  let ns : List Nat := [21462959428162, 37933151759648, 20895238455325, 178274472]
  ∀ (k : Nat) (terms : Fin k → Nat),
    (∀ x ∈ ps, ∃ i, terms i &&& x = terms i) →
    (∀ n ∈ ns, ∀ i, terms i &&& n ≠ terms i) → 44 ≤ k := by
  intro ps ns k terms cover reject
  let row := fun (i : Fin 44) => ps.getD i.val 0
  have member : ∀ i, row i ∈ ps := by decide
  have collision : ∀ i j : Fin 44, i ≠ j →
      ns.any (fun n => let z := row i &&& row j; decide (z &&& n = z)) = true := by
    decide
  choose tag hit using fun i => cover (row i) (member i)
  have injective : Function.Injective tag := by
    intro i j eq
    by_contra distinct
    obtain ⟨n,hn,h⟩ := List.any_eq_true.mp (collision i j distinct)
    have common := of_decide_eq_true h
    have hj := hit j
    rw [← eq] at hj
    have both : terms (tag i) &&& (row i &&& row j) = terms (tag i) := by
      rw [← Nat.and_assoc, hit i, hj]
    apply reject n hn (tag i)
    calc terms (tag i) &&& n = (terms (tag i) &&& (row i &&& row j)) &&& n := by rw [both]
         _ = terms (tag i) := by rw [Nat.and_assoc, common, both]
  simpa using Fintype.card_le_of_injective tag injective
