import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Finset.Card

/-! A monotone DNF is false when the zero wires hit every term. A CNF is
false when the zero wires contain one of its clauses. The minimal hitting
sets must occur literally in every equivalent CNF. -/
theorem PEqualNP.Research.PlaneMinimalTransversalCNF :
  ∀ {ι : Type} (terms clauses : List (Finset ι)),
    let hits := fun (z : Finset ι) => ∀ e ∈ terms, ∃ i ∈ e, i ∈ z
    (∀ z, hits z ↔ ∃ c ∈ clauses, c ⊆ z) ↔
      (∀ c ∈ clauses, hits c) ∧
      (∀ z, hits z → (∀ u : Finset ι, u ⊂ z → ¬ hits u) → z ∈ clauses) := by
  classical
  intro ι terms clauses hits
  constructor
  · intro equiv
    have valid : ∀ c ∈ clauses, hits c :=
      fun c hc => (equiv c).2 ⟨c, hc, fun _ hi => hi⟩
    refine ⟨valid, ?_⟩
    intro z hz minimal
    obtain ⟨c, hc, sub⟩ := (equiv z).1 hz
    by_cases eq : c = z
    · exact eq ▸ hc
    · exact (minimal c (lt_of_le_of_ne sub eq) (valid c hc)).elim
  · rintro ⟨valid, required⟩ z
    constructor
    · induction z using Finset.strongInductionOn with
      | _ z ih =>
        intro hz
        by_cases minimal : ∀ u : Finset ι, u ⊂ z → ¬ hits u
        · exact ⟨z, required z hz minimal, fun _ hi => hi⟩
        · push_neg at minimal
          obtain ⟨u, sub, hu⟩ := minimal
          obtain ⟨c, hc, included⟩ := ih u sub hu
          exact ⟨c, hc, included.trans (le_of_lt sub)⟩
    · rintro ⟨c, hc, sub⟩ e he
      obtain ⟨i, hi, member⟩ := valid c hc e he
      exact ⟨i, hi, sub member⟩
