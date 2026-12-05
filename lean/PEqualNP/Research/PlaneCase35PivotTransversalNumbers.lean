import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Finset.Card

/-! Transversal numbers of witness complements for Case 35 at (8,369,2523) and (9,81).
The connection from the recorded witnesses to the circuit cover screen is external. -/
namespace PEqualNP.Research.SixPivotCertificate

private def impossible : Nat → List (List Nat) → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | k+1, b :: bs => b.all (fun r => impossible k (bs.filter (fun c => !(c.contains r))))

private theorem sound (k : Nat) (bs : List (List Nat)) (s : Finset Nat)
    (h : impossible k bs = true) (hits : ∀ b ∈ bs, ∃ r ∈ b, r ∈ s) : k < s.card := by
  induction k generalizing bs s with
  | zero =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨r, _, hr⟩ := hits b (by simp)
      exact Finset.card_pos.mpr ⟨r, hr⟩
  | succ k ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨r, hr, hs⟩ := hits b (by simp)
      have sub := List.all_eq_true.mp h r hr
      have lt := ih _ (s.erase r) sub (by
        intro c hc
        obtain ⟨hc', hn⟩ := List.mem_filter.mp hc
        obtain ⟨t, ht, hts⟩ := hits c (by simp [hc'])
        refine ⟨t, ht, Finset.mem_erase.mpr ⟨?_, hts⟩⟩
        rintro rfl
        simp [ht] at hn)
      rw [Finset.card_erase_of_mem hs] at lt
      omega

private theorem packing (bs : List (List Nat)) (s : Finset Nat)
    (pair : bs.Pairwise (fun b c => ∀ r ∈ b, r ∉ c))
    (hits : ∀ b ∈ bs, ∃ r ∈ b, r ∈ s) : bs.length ≤ s.card := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨r, hr, hs⟩ := hits b (by simp)
    obtain ⟨disj, tail⟩ := List.pairwise_cons.mp pair
    have bound := ih (s.erase r) tail (by
      intro c hc
      obtain ⟨t, ht, hts⟩ := hits c (by simp [hc])
      refine ⟨t, ht, Finset.mem_erase.mpr ⟨?_, hts⟩⟩
      rintro rfl
      exact disj c hc t hr ht)
    rw [Finset.card_erase_of_mem hs] at bound
    have := Finset.card_pos.mpr ⟨r,hs⟩
    simp only [List.length_cons]
    omega

end PEqualNP.Research.SixPivotCertificate

open PEqualNP.Research.SixPivotCertificate in
theorem PEqualNP.Research.PlaneCase35PivotTransversalNumbers : (let blocks : List (List Nat) := [[46, 198, 379], [48, 198, 200], [48, 200, 379], [46, 197, 198, 276], [48, 197, 200, 276], [46, 198, 306, 307, 310], [48, 200, 306, 307, 310], [197, 276, 306, 307, 310], [46, 198, 254, 255, 258, 261], [46, 198, 299, 305, 308, 316], [48, 200, 254, 255, 258, 261], [48, 200, 299, 305, 308, 316], [197, 254, 255, 258, 261, 276], [197, 276, 299, 305, 308, 316], [197, 276, 377, 379, 380, 402, 418], [254, 255, 258, 261, 306, 307, 310], [299, 305, 306, 307, 308, 310, 316], [254, 255, 258, 261, 299, 305, 308, 316], [306, 307, 310, 377, 379, 380, 402, 418], [254, 255, 258, 261, 377, 379, 380, 402, 418], [299, 305, 308, 316, 377, 379, 380, 402, 418], [53, 58, 148, 258, 261, 280, 306, 307, 310, 318], [158, 164, 241, 315, 316, 317, 318, 377, 379, 380, 402, 418]]
  let hits := fun (s : Finset Nat) => ∀ b ∈ blocks, ∃ r ∈ b, r ∈ s
  (∃ s : Finset Nat, hits s ∧ s.card = 6) ∧ ∀ s : Finset Nat, hits s → 6 ≤ s.card) ∧
  (let blocks : List (List Nat) := [[273, 276, 282], [274, 278, 306], [325, 327, 329], [198, 200, 204], [445, 446, 447], [377, 378, 379], [41, 44, 46, 47], [48, 53, 55, 58], [299, 307, 308, 310, 316], [287, 290, 291, 293, 318]]
  let hits := fun (s : Finset Nat) => ∀ b ∈ blocks, ∃ r ∈ b, r ∈ s
  (∃ s : Finset Nat, hits s ∧ s.card = 10) ∧ ∀ s : Finset Nat, hits s → 10 ≤ s.card) := by
  constructor
  · intro blocks hits
    constructor
    · refine ⟨{46,48,197,254,306,316}, ?_, by decide⟩
      decide
    · intro s h
      exact sound 5 blocks s (by decide) h
  · intro blocks hits
    constructor
    · refine ⟨{46,48,204,282,290,306,307,327,378,447}, ?_, by decide⟩
      decide
    · intro s h
      exact packing blocks s (by decide) h
