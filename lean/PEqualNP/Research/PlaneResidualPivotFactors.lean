import PEqualNP.Defs.MetaComplexityLgpMono

/-! Factor a conjunction across two banks and restrict the negative rows
    required of the old factors to those surviving the added factors. -/
namespace PEqualNP.Research.PlaneResidualPivotFactors.Core
abbrev Col := List Bool → Bool
def meet (fs : List Col) : Col := fun x => fs.all (fun w => w x)
def over (bank fs : List Col) : Prop := ∀ w ∈ fs, w ∈ bank
def clean (neg w : Col) : Prop := ∀ x, neg x = true → w x = false
private theorem splitFactors (base extra fs : List Col) (ok : over (base ++ extra) fs) :
    ∃ old added : List Col, over base old ∧ over extra added ∧
      ∀ x, meet fs x = (meet old x && meet added x) := by
  induction fs with
  | nil => exact ⟨[], [], by simp [over], by simp [over], by simp [meet]⟩
  | cons w ws ih =>
    obtain ⟨old,added,ho,ha,he⟩ := ih (fun u hu => ok u (by simp [hu]))
    rcases List.mem_append.mp (ok w (by simp)) with hb | hx
    · exact ⟨w::old, added, List.forall_mem_cons.mpr ⟨hb,ho⟩, ha, fun x => by
        simp only [meet,List.all_cons] at he ⊢
        rw [he x, Bool.and_assoc]⟩
    · exact ⟨old, w::added, ho, List.forall_mem_cons.mpr ⟨hx,ha⟩, fun x => by
        simp only [meet,List.all_cons] at he ⊢
        rw [he x, Bool.and_left_comm]⟩
end PEqualNP.Research.PlaneResidualPivotFactors.Core
open PEqualNP.Research.PlaneResidualPivotFactors.Core in
theorem PEqualNP.Research.PlaneResidualPivotFactors : ∀ (neg z : Col) (base extra : List Col),
  (∃ fs, over (base ++ extra) fs ∧ clean neg z ∧ z = meet fs) ↔
  ∃ old added, over base old ∧ over extra added ∧
    clean (fun x => neg x && meet added x) (meet old) ∧
    z = fun x => meet old x && meet added x := by
  intro neg z base extra
  constructor
  · rintro ⟨fs,ok,h,rfl⟩
    obtain ⟨old,added,ho,ha,he⟩ := splitFactors base extra fs ok
    refine ⟨old,added,ho,ha,?_,funext he⟩
    intro x hx
    obtain ⟨hn,hg⟩ : neg x = true ∧ meet added x = true := by simpa using hx
    have hz := h x hn
    simpa [he x,hg] using hz
  · rintro ⟨old,added,ho,ha,h,rfl⟩
    refine ⟨old ++ added,?_,?_,?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with h₁ | h₂
      · exact List.mem_append_left _ (ho w h₁)
      · exact List.mem_append_right _ (ha w h₂)
    · intro x hx
      cases hg : meet added x with
      | false => simp [hg]
      | true => simp [h x (by simp [hx,hg])]
    · funext x
      simp [meet]
