import PEqualNP.Defs.MetaComplexityLgpMono

/-! Group first-OR grants by their least signed upper bound and decide whether
    a single free conjunction dominates the entire group. -/
namespace PEqualNP.Research.PlaneJointGrantEnvelope.Core
abbrev Col := List Bool → Bool
def dom (P N : Col) (a b : Col) := ∀ x,
  (P x = true → a x = true → b x = true) ∧ (N x = true → b x = true → a x = true)
def env (P : Col) (gs : List Col) : Col := fun x =>
  if P x then gs.any (fun g => g x) else gs.all (fun g => g x)
def meet (fs : List Col) : Col := fun x => fs.all (fun w => w x)
def eligible (P z w : Col) := ∀ x, P x = true → z x = true → w x = true
noncomputable def factors (P z : Col) (bank : List Col) := bank.filter
  (fun w => @decide (eligible P z w) (Classical.propDecidable _))
private theorem joint {P N : Col} (disj : ∀ x, P x = true → N x = false)
    (gs : List Col) (w : Col) :
    dom P N (env P gs) w ↔ ∀ g ∈ gs, dom P N g w := by
  constructor
  · intro h g hg x
    refine ⟨fun hp hx => (h x).1 hp ?_, fun hn hx => ?_⟩
    · simpa [env,hp] using (show ∃ g ∈ gs, g x = true from ⟨g,hg,hx⟩)
    · have hp : P x = false := by cases e : P x <;> simp_all
      have all := (h x).2 hn hx
      exact (List.all_eq_true.mp (by simpa [env,hp] using all)) g hg
  · intro h x
    constructor
    · intro hp hx
      obtain ⟨g,hg,hit⟩ := List.any_eq_true.mp (by simpa [env,hp] using hx : gs.any (fun g => g x) = true)
      exact ((h g hg) x).1 hp hit
    · intro hn hx
      have hp : P x = false := by cases e : P x <;> simp_all
      simp only [env,hp,Bool.false_eq_true,ite_false,List.all_eq_true]
      exact fun g hg => ((h g hg) x).2 hn hx

private theorem canonical (P N z : Col) (bank : List Col) :
    dom P N z (meet (factors P z bank)) ↔
    ∃ fs : List Col, (∀ w ∈ fs, w ∈ bank) ∧ dom P N z (meet fs) := by
  classical
  constructor
  · intro h
    exact ⟨_,fun _ hw => (List.mem_filter.mp hw).1,h⟩
  · rintro ⟨fs,mem,h⟩ x
    constructor
    · intro hp hz
      apply List.all_eq_true.mpr
      intro w hw
      exact (of_decide_eq_true (List.mem_filter.mp hw).2 : eligible P z w) x hp hz
    · intro hn hc
      apply (h x).2 hn
      apply List.all_eq_true.mpr
      intro w hw
      have ok : eligible P z w := fun y hp hz =>
        (List.all_eq_true.mp ((h y).1 hp hz)) w hw
      exact (List.all_eq_true.mp hc) w (List.mem_filter.mpr ⟨mem w hw,decide_eq_true ok⟩)
end PEqualNP.Research.PlaneJointGrantEnvelope.Core
open PEqualNP.Research.PlaneJointGrantEnvelope.Core in
theorem PEqualNP.Research.PlaneJointGrantEnvelope : ∀ (P N : Col), (∀ x, P x = true → N x = false) →
  ∀ (gs bank : List Col),
    (∀ w, dom P N (env P gs) w ↔ ∀ g ∈ gs, dom P N g w) ∧
    ((∀ g ∈ gs, dom P N g (meet (factors P (env P gs) bank))) ↔
      ∃ fs : List Col, (∀ w ∈ fs, w ∈ bank) ∧ ∀ g ∈ gs, dom P N g (meet fs)) := by
  intro P N disj gs bank
  refine ⟨joint disj gs,?_⟩
  simp only [← joint disj gs]
  exact canonical P N (env P gs) bank
