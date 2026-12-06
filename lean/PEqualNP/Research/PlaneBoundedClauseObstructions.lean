import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Finset.Card

/-! A bank of wires separates positive and negative rows by a monotone CNF with
m clauses exactly when one can color the negative rows with m colors while
avoiding small monochromatic obstructions. Each obstruction needs at most one
negative row per live wire of the positive row that it covers. -/

theorem PEqualNP.Research.PlaneBoundedClauseObstructions :
  ∀ {ι α β : Type} (m k : Nat) (pos : α → Finset ι) (neg : β → ι → Prop),
    (∀ p, (pos p).card ≤ k) →
    ((∃ clause : Fin m → ι → Prop,
      (∀ c p, ∃ w ∈ pos p, clause c w) ∧
      (∀ q, ∃ c, ∀ w, clause c w → ¬ neg q w)) ↔
     ∃ color : β → Fin m, ∀ c (T : Finset β), T.card ≤ k →
       (∀ q ∈ T, color q = c) → ∀ p, ∃ w ∈ pos p, ∀ q ∈ T, ¬ neg q w) := by
  classical
  intro ι α β m k pos neg width
  constructor
  · rintro ⟨clause, accepts, rejects⟩
    let color := fun q => (rejects q).choose
    refine ⟨color, ?_⟩
    intro c T _ mono p
    obtain ⟨w, hw, hit⟩ := accepts c p
    refine ⟨w, hw, ?_⟩
    intro q hq
    have rejectsAt : ∀ i, clause (color q) i → ¬ neg q i := (rejects q).choose_spec
    rw [mono q hq] at rejectsAt
    exact rejectsAt w hit
  · rintro ⟨color, localTest⟩
    let clause := fun (c : Fin m) (w : ι) => ∀ q, color q = c → ¬ neg q w
    refine ⟨clause, ?_, fun q => ⟨color q, fun w h => h q rfl⟩⟩
    intro c p
    by_contra failure
    have witnesses (i : { w // w ∈ pos p }) :
        ∃ q, color q = c ∧ neg q i.val := by
      by_contra missing
      apply failure
      refine ⟨i.val, i.property, ?_⟩
      intro q hc hneg
      exact missing ⟨q, hc, hneg⟩
    let pick := fun i => (witnesses i).choose
    let T := (pos p).attach.image pick
    have small : T.card ≤ k := by
      exact Finset.card_image_le.trans (by simpa using width p)
    have mono : ∀ q ∈ T, color q = c := by
      intro q hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (witnesses i).choose_spec.1
    obtain ⟨w, hw, gap⟩ := localTest c T small mono p
    let i : { w // w ∈ pos p } := ⟨w, hw⟩
    exact gap (pick i) (Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩)
      (witnesses i).choose_spec.2
