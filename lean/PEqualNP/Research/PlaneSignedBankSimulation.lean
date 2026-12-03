import PEqualNP.Defs.MetaComplexityLgpMono

/-! Signed replacement on selected rows preserves feasibility at a fixed OR budget. -/
namespace PEqualNP.Research.PlaneSignedBankSimulation.Core
abbrev Col := List Bool → Bool
def meet (cs : List Col) : Col := fun x => cs.all (fun c => c x)
def joinCols (cs : List Col) : Col := fun x => cs.any (fun c => c x)
def term (b : List Col) (c : Col) := ∃ factors : List Col,
  (∀ w ∈ factors, w ∈ b) ∧ c = meet factors
def reachable (base : List Col) (q : Nat) : List Col → Prop :=
  Nat.rec (fun b => b = base) (fun _ prev b => ∃ old args : List Col,
    prev old ∧ args.length ≤ 2 ∧ (∀ a ∈ args, term old a) ∧ b = joinCols args :: old) q
def dom (P N : Col) (a b : Col) := ∀ x,
  (P x = true → a x = true → b x = true) ∧ (N x = true → b x = true → a x = true)
def sim (P N : Col) (a b : List Col) := ∀ w ∈ a, ∃ v, term b v ∧ dom P N w v
private theorem atom {b : List Col} {c : Col} (hc : c ∈ b) : term b c := by
  refine ⟨[c],by simpa using hc,?_⟩
  funext x
  simp [meet]
private theorem weaken {b : List Col} {c : Col} (v : Col) (h : term b c) : term (v::b) c := by
  obtain ⟨fs,hf,eq⟩ := h
  exact ⟨fs,fun w hw => List.mem_cons_of_mem _ (hf w hw),eq⟩
private theorem pack {b : List Col} (cs : List Col) (h : ∀ c ∈ cs, term b c) :
    term b (meet cs) := by
  induction cs with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons c cs ih =>
    obtain ⟨a,ha,ea⟩ := h c (by simp)
    obtain ⟨d,hd,ed⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    refine ⟨a++d,fun w hw => (List.mem_append.mp hw).elim (ha w) (hd w),?_⟩
    funext x
    have e := congrFun ed x
    simpa [meet,ea,List.all_append] using congrArg (fun z => (meet a x) && z) e

private theorem liftArgs {P N : Col} {b : List Col} (args : List Col)
    (h : ∀ w ∈ args, ∃ v, term b v ∧ dom P N w v) :
    ∃ vs : List Col, vs.length = args.length ∧ (∀ v ∈ vs, term b v) ∧
      dom P N (meet args) (meet vs) ∧ dom P N (joinCols args) (joinCols vs) := by
  induction args with
  | nil => exact ⟨[], rfl, by simp, fun _ => ⟨fun _ a => a, fun _ a => a⟩,
      fun _ => ⟨fun _ a => a, fun _ a => a⟩⟩
  | cons a as ih =>
    obtain ⟨v,hv,dv⟩ := h a (by simp)
    obtain ⟨vs,len,good,dm,dj⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    refine ⟨v::vs,by simp [len],?_,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact good w hw
    · intro x
      have ha := dv x
      have hb := dm x
      change (_ → (a x && meet as x) = true → (v x && meet vs x) = true) ∧
        (_ → (v x && meet vs x) = true → (a x && meet as x) = true)
      simp only [Bool.and_eq_true] at *
      exact ⟨fun p h => ⟨ha.1 p h.1, hb.1 p h.2⟩, fun n h => ⟨ha.2 n h.1, hb.2 n h.2⟩⟩
    · intro x
      have ha := dv x
      have hb := dj x
      change (_ → (a x || joinCols as x) = true → (v x || joinCols vs x) = true) ∧
        (_ → (v x || joinCols vs x) = true → (a x || joinCols as x) = true)
      simp only [Bool.or_eq_true] at *
      exact ⟨fun p h => h.imp (ha.1 p) (hb.1 p), fun n h => h.imp (ha.2 n) (hb.2 n)⟩

private theorem liftTerm {P N : Col} {a b : List Col} (s : sim P N a b)
    {w : Col} (h : term a w) : ∃ v, term b v ∧ dom P N w v := by
  obtain ⟨fs,good,rfl⟩ := h
  obtain ⟨vs,_,g,d,_⟩ := liftArgs fs (fun u hu => s u (good u hu))
  exact ⟨meet vs,pack vs g,d⟩

end PEqualNP.Research.PlaneSignedBankSimulation.Core
open PEqualNP.Research.PlaneSignedBankSimulation.Core in
theorem PEqualNP.Research.PlaneSignedBankSimulation : ∀ (P N : Col) (a b : List Col), sim P N a b →
  ∀ (q : Nat) (final : List Col), reachable a q final →
    ∃ next : List Col, reachable b q next ∧
      ∀ out : Col, term final out → ∃ v, term next v ∧ dom P N out v := by
  intro P N a b init q
  suffices aux : ∀ final, reachable a q final →
      ∃ next, reachable b q next ∧ sim P N final next by
    intro final hf
    obtain ⟨next,hn,s⟩ := aux final hf
    exact ⟨next,hn,fun _ h => liftTerm s h⟩
  induction q with
  | zero =>
    intro final hf
    change final = a at hf
    subst final
    exact ⟨b,rfl,init⟩
  | succ q ih =>
    intro final hf
    obtain ⟨old,args,ho,limit,good,rfl⟩ := hf
    obtain ⟨bank,hb,s⟩ := ih old ho
    obtain ⟨vs,len,g,_,d⟩ := liftArgs args (fun w hw => liftTerm s (good w hw))
    refine ⟨joinCols vs :: bank,⟨bank,vs,hb,by omega,g,rfl⟩,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨_,atom (by simp),d⟩
    · obtain ⟨v,t,domv⟩ := s w hw
      exact ⟨v,weaken _ t,domv⟩
