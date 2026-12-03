import PEqualNP.Defs.MetaComplexityLgpMono

/-! If each new binary OR is false on the same set of rows, a cover by
    free conjunctions over the final bank pulls back to the initial bank
    at a cost of at most one additional term per OR, even with fan-out. -/
namespace PEqualNP.Research.PlaneSimultaneousPivotCover.Core
abbrev Col := List Bool → Bool
def meet (fs : List Col) : Col := fun x => fs.all (fun w => w x)
def unionTerms (ds : List (List Col)) : Col := fun x => ds.any (fun fs => meet fs x)
def valid (neg : Col) (bank fs : List Col) : Prop :=
  (∀ w ∈ fs, w ∈ bank) ∧ ∀ x, neg x = true → meet fs x = false
def trace (neg : Col) (base : List Col) (q : Nat) : List Col → Prop :=
  Nat.rec (fun bank => bank = base) (fun _ prev bank =>
    ∃ old : List Col, ∃ args : List (List Col), prev old ∧ args.length ≤ 2 ∧
      (∀ fs ∈ args, valid neg old fs) ∧ bank = unionTerms args :: old) q
end PEqualNP.Research.PlaneSimultaneousPivotCover.Core
open PEqualNP.Research.PlaneSimultaneousPivotCover.Core in
theorem PEqualNP.Research.PlaneSimultaneousPivotCover : ∀ (neg : Col) (base : List Col) (q : Nat) (bank : List Col),
  trace neg base q bank → ∀ ds : List (List Col), (∀ fs ∈ ds, valid neg bank fs) →
  ∃ us : List (List Col), us.length ≤ ds.length + q ∧
    (∀ fs ∈ us, valid neg base fs) ∧ ∀ x, unionTerms ds x = true → unionTerms us x = true := by
  classical
  intro neg base q
  induction q with
  | zero =>
    intro bank h ds hd
    change bank = base at h
    subst bank
    exact ⟨ds, Nat.le_refl _, hd, fun _ hx => hx⟩
  | succ q ih =>
    intro bank ht ds hd
    obtain ⟨old,args,hprev,hlen,ha,rfl⟩ := ht
    let v := unionTerms args
    have dropHead (fs : List Col) (hf : fs ∈ ds) (absent : v ∉ fs) : valid neg old fs := by
      refine ⟨?_, (hd fs hf).2⟩
      intro w hw
      rcases List.mem_cons.mp ((hd fs hf).1 w hw) with e | ho
      · exact False.elim (absent (by simpa only [e] using hw))
      · exact ho
    by_cases used : ∃ fs ∈ ds, v ∈ fs
    · let keep := ds.filter (fun fs => decide (v ∉ fs))
      obtain ⟨fs,hfs,hv⟩ := used
      have shorter : keep.length < ds.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨fs,hfs,by simp [hv]⟩
      have legal : ∀ f ∈ keep ++ args, valid neg old f := by
        intro f hf
        rcases List.mem_append.mp hf with hk | hb
        · obtain ⟨hm,hn⟩ := List.mem_filter.mp hk
          exact dropHead f hm (of_decide_eq_true hn)
        · exact ha f hb
      obtain ⟨us,hu,hvalid,hcover⟩ := ih old hprev (keep ++ args) legal
      refine ⟨us,by rw [List.length_append] at hu; omega,hvalid,?_⟩
      intro x hx
      apply hcover
      obtain ⟨f,hf,hit⟩ := List.any_eq_true.mp hx
      apply List.any_eq_true.mpr
      by_cases contains : v ∈ f
      · have hvx : v x = true := List.all_eq_true.mp hit v contains
        obtain ⟨a,ham,hay⟩ := List.any_eq_true.mp hvx
        exact ⟨a,List.mem_append_right _ ham,hay⟩
      · exact ⟨f,List.mem_append_left _ (List.mem_filter.mpr ⟨hf,decide_eq_true contains⟩),hit⟩
    · obtain ⟨us,hu,hvalid,hcover⟩ := ih old hprev ds
          (fun f hf => dropHead f hf (fun hv => used ⟨f,hf,hv⟩))
      exact ⟨us,by omega,hvalid,hcover⟩
