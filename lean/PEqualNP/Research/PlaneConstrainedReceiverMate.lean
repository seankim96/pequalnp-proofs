import Mathlib.Logic.Relation

namespace PEqualNP.Research.PlaneConstrainedReceiverMate

private theorem same_orientation {x y u v : Bool} (h : x ≠ y) (k : u ≠ v) :
    (u = x ↔ v = y) := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all

private theorem opposite {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

end PEqualNP.Research.PlaneConstrainedReceiverMate

open PEqualNP.Research.PlaneConstrainedReceiverMate in
theorem PEqualNP.Research.PlaneConstrainedReceiverMate :
∀ {R C : Type} (edge : R → R → Prop) (pin : R → Bool)
    (allowed : R → Bool → Prop) (color : R → C),
    let critical := fun a b => edge a b ∧ color a = color b
    (∃ mate : R → Bool, (∀ a, allowed a (mate a)) ∧
      ∀ a b, edge a b → color a ≠ color b ∨ (pin a ≠ pin b ∧ mate a ≠ mate b)) ↔
    ((∀ a b, critical a b → pin a ≠ pin b) ∧
     ∀ a b, Relation.EqvGen critical a b → allowed a (pin a) ∨ allowed b (!(pin b))) := by
  classical
  intro R C edge pin allowed color critical
  constructor
  · rintro ⟨mate, admissible, separates⟩
    have different (a b : R) (e : critical a b) : pin a ≠ pin b ∧ mate a ≠ mate b :=
      (separates a b e.1).resolve_left (fun h => h e.2)
    refine ⟨fun a b e => (different a b e).1, ?_⟩
    intro a b path
    have orientation : mate a = pin a ↔ mate b = pin b := by
      induction path with
      | rel u v step => exact same_orientation (different u v step).1 (different u v step).2
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ left right => exact left.trans right
    by_cases h : mate a = pin a
    · exact Or.inl (h ▸ admissible a)
    · exact Or.inr (opposite (fun e => h (orientation.mpr e)) ▸ admissible b)
  · rintro ⟨cross, compatible⟩
    let flip := fun a => ∃ u, Relation.EqvGen critical u a ∧ ¬ allowed u (pin u)
    let mate := fun a => if flip a then !(pin a) else pin a
    refine ⟨mate, ?_, ?_⟩
    · intro a
      by_cases h : flip a
      · obtain ⟨u, path, absent⟩ := h
        have chosen := (compatible u a path).resolve_left absent
        simpa [mate, show flip a from ⟨u,path,absent⟩] using chosen
      · have yes : allowed a (pin a) := by
          exact Classical.byContradiction (fun no => h ⟨a, .refl a, no⟩)
        simpa [mate,h] using yes
    · intro a b e
      by_cases same : color a = color b
      · right
        have step : critical a b := ⟨e,same⟩
        have path := Relation.EqvGen.rel a b step
        have agree : flip a ↔ flip b := by
          constructor
          · rintro ⟨u,p,h⟩
            exact ⟨u,.trans u a b p path,h⟩
          · rintro ⟨u,p,h⟩
            exact ⟨u,.trans u b a p (.symm a b path),h⟩
        have diff := cross a b step
        refine ⟨diff, ?_⟩
        by_cases h : flip a
        · simpa [mate,h,agree.mp h] using diff
        · have hb : ¬ flip b := fun fb => h (agree.mpr fb)
          simpa [mate,h,hb] using diff
      · exact Or.inl same
