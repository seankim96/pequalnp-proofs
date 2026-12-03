import PEqualNP.Defs.MetaComplexityLgpMono
namespace PEqualNP.Research.PlaneCircuitFreeAndBudget.Core
abbrev Col := List Bool → Bool
def zero : Col := fun _ => false
def meet (cs : List Col) : Col := fun x => cs.all (fun c => c x)
def joinCols (cs : List Col) : Col := fun x => cs.any (fun c => c x)
def term (b : List Col) (c : Col) := ∃ factors : List Col,
  (∀ w ∈ factors, w ∈ b) ∧ c = meet factors
def initial (n : Nat) : List Col :=
  zero :: (List.range n).map (fun j x => x.getD j false)
def reachable (base : List Col) (q : Nat) : List Col → Prop :=
  Nat.rec (fun b => b = base) (fun _ prev b => ∃ old args : List Col,
    prev old ∧ args.length ≤ 2 ∧ (∀ a ∈ args, term old a) ∧ b = joinCols args :: old) q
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
private theorem rd {b : List Col} (names : List Col) (all : ∀ c ∈ names, term b c)
    (z : term b zero) (i : Nat) : term b (names.getD i zero) := by
  by_cases hi : i < names.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact all _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega : names.length ≤ i)]; exact z
private theorem lookup (names : List Col) (x : List Bool) (i : Nat) :
    (names.map (fun c => c x)).getD i false = (names.getD i zero) x := by
  induction names generalizing i with
  | nil => rfl
  | cons c cs ih => cases i with
    | zero => rfl
    | succ i => exact ih i
open PEqualNP.CircuitLowerBounds
private def evalGate (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map (fun j => ws.getD j false))]
private theorem liftProgram (gs : List Gate) (base b names : List Col) (q : Nat)
    (r : reachable base q b) (z : term b zero) (h : ∀ c ∈ names, term b c)
    (ok : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ (final ns : List Col), reachable base (q + gs.countP (fun g => @decide (g.op = GateOp.or) (Classical.propDecidable _))) final ∧
      term final zero ∧ (∀ c ∈ ns, term final c) ∧ ∀ x,
      gs.foldl evalGate (names.map (fun w => w x)) = ns.map (fun w => w x) := by
  induction gs generalizing b names q with
  | nil => exact ⟨b,names,by simpa using r,z,h,fun _ => rfl⟩
  | cons g gs ih =>
    have hg := ok g (by simp)
    have tail := fun t (ht : t ∈ gs) => ok t (List.mem_cons_of_mem _ ht)
    let args : List Col := g.inputs.map (fun i => names.getD i zero)
    have all : ∀ t ∈ args, term b t := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact rd names h z i
    have vals (x : List Bool) : args.map (fun t => t x) =
        g.inputs.map (fun i => (names.map (fun c => c x)).getD i false) := by
      simp only [args,List.map_map,Function.comp_def,lookup]
    have op : g.op = GateOp.and ∨ g.op = GateOp.or := hg.1
    rcases op with hand | hor
    · let nm := names ++ [meet args]
      have all' : ∀ t ∈ nm, term b t := by
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact h t ht
        · simpa only [List.mem_singleton.mp ht] using pack args all
      obtain ⟨f,v,rf,zf,hv,e⟩ := ih b nm q r z all' tail
      refine ⟨f,v,by simpa [List.countP_cons,hand] using rf,zf,hv,?_⟩
      intro x
      have eq : evalGate (names.map (fun c => c x)) g = nm.map (fun c => c x) := by
        unfold evalGate
        rw [← vals x,hand]
        simp [GateOp.eval,nm,meet,List.all_map,Function.comp_def]
      simpa only [List.foldl_cons,eq] using e x
    · let v := joinCols args
      have r' : reachable base (q+1) (v::b) := ⟨b,args,r,by simpa [args] using hg.2,all,rfl⟩
      have all' : ∀ c ∈ names ++ [v], term (v::b) c := by
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact weaken v (h c hc)
        · exact atom (by simp [List.mem_singleton.mp hc])
      obtain ⟨f,ns,rf,zf,hv,e⟩ := ih (v::b) (names++[v]) (q+1) r' (weaken v z) all' tail
      refine ⟨f,ns,by simpa [List.countP_cons,hor,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using rf,zf,hv,?_⟩
      intro x
      have eq : evalGate (names.map (fun c => c x)) g = (names++[v]).map (fun c => c x) := by
        unfold evalGate
        rw [← vals x,hor]
        simp [GateOp.eval,v,joinCols,List.any_map,Function.comp_def]
      simpa only [List.foldl_cons,eq] using e x

end PEqualNP.Research.PlaneCircuitFreeAndBudget.Core
open PEqualNP.Research.PlaneCircuitFreeAndBudget.Core in
theorem PEqualNP.Research.PlaneCircuitFreeAndBudget : ∀ (n : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 C →
    ∃ (b : List Col) (out : Col), reachable (initial n)
      (C.gates.countP (fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.or) (Classical.propDecidable _))) b ∧
      term b out ∧ ∀ x : List Bool, x.length = n → C.eval x = out x := by
  intro n C mono
  let names : List Col := (List.range n).map (fun j x => x.getD j false)
  have hi : ∀ c ∈ names, term (initial n) c := fun c hc => atom (List.mem_cons_of_mem _ hc)
  obtain ⟨b,ns,hr,hz,hs,eq⟩ := liftProgram C.gates (initial n) (initial n) names 0 rfl
    (atom (by simp [initial])) hi mono
  refine ⟨b,ns.getD C.output zero,by simpa using hr,rd ns hs hz _,?_⟩
  intro x len
  have inp : names.map (fun c => c x) = x := by
    apply List.ext_getElem
    · simp [names,len]
    · intro i a b
      simp only [names,List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ b]
  have e := eq x
  rw [inp] at e
  change (C.gates.foldl evalGate x).getD C.output false = _
  rw [e,lookup]
