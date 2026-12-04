import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! A finite packing certificate for a lower bound on OR gates in a monotone circuit. -/
namespace PEqualNP.Research.PlaneGrant1889TriangleOptimumPacking.Core
abbrev Col := Nat → Bool
def meet (fs : List Col) : Col := fun x => fs.all (fun w => w x)
def joinTerms (ds : List (List Col)) : Col := fun x => ds.any (fun fs => meet fs x)
def legal (bank fs : List Col) : Prop := ∀ w ∈ fs, w ∈ bank
def zero : Col := fun _ => false
variable {width : Nat}
def inputs (width : Nat) : List Col := zero :: (List.range width).map (fun j x => Nat.testBit x j)
def trace (width : Nat) (outs : List Col) : List Col → Prop :=
  List.rec (fun bank => bank = inputs width) (fun z _ prev bank =>
    ∃ old : List Col, ∃ args : List (List Col), prev old ∧ args.length ≤ 2 ∧
      (∀ fs ∈ args, legal old fs) ∧ z = joinTerms args ∧ bank = z :: old) outs
private def Good (ns : List Nat) (bank fs : List Col) :=
  legal bank fs ∧ ∀ n ∈ ns, meet fs n = false

private theorem pull (ns : List Nat) (pivot : Nat) (outs : List Col) :
    ∀ bank, trace width outs bank →
    (∀ w ∈ outs, ∀ n ∈ ns, w n = w pivot) →
    ∀ ds : List (List Col), (∀ f ∈ ds, Good ns bank f) →
    ∃ us : List (List Col), us.length ≤ ds.length + (outs.filter (fun w => !(w pivot))).length ∧
      (∀ f ∈ us, Good ns (inputs width) f) ∧ ∀ x, joinTerms ds x = true → joinTerms us x = true := by
  classical
  induction outs with
  | nil =>
    intro bank h _ ds hd
    change bank = inputs width at h
    subst bank
    exact ⟨ds,by simp,hd,fun _ hx => hx⟩
  | cons z tail ih =>
    intro bank ht uniform ds hd
    obtain ⟨old,args,prev,hlen,allowed,hz,rfl⟩ := ht
    have u := uniform z (by simp)
    have ind := ih old prev (fun w hw => uniform w (List.mem_cons_of_mem _ hw))
    by_cases dirt : z pivot = true
    · let strip (f : List Col) := f.filter (fun w => decide (w ≠ z))
      have sg (f : List Col) (hf : f ∈ ds) : Good ns old (strip f) := by
        constructor
        · intro w hw
          obtain ⟨hm,hn⟩ := List.mem_filter.mp hw
          exact (List.mem_cons.mp ((hd f hf).1 w hm)).resolve_left (of_decide_eq_true hn)
        · intro n hn
          cases h : meet (strip f) n with
          | false => rfl
          | true =>
            have orig : meet f n = true := by
              apply List.all_eq_true.mpr
              intro w hw
              by_cases eq : w = z
              · simpa [eq,u n hn] using dirt
              · exact List.all_eq_true.mp h w (List.mem_filter.mpr ⟨hw,decide_eq_true eq⟩)
            simp [(hd f hf).2 n hn] at orig
      obtain ⟨us,hu,good,cover⟩ := ind (ds.map strip) (by
        intro g hg
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
        exact sg f hf)
      refine ⟨us,by simpa [dirt] using hu,good,?_⟩
      intro x hx
      obtain ⟨f,hf,hit⟩ := List.any_eq_true.mp hx
      apply cover
      exact List.any_eq_true.mpr ⟨strip f,List.mem_map.mpr ⟨f,hf,rfl⟩,
        List.all_eq_true.mpr (fun w hw => List.all_eq_true.mp hit w (List.mem_filter.mp hw).1)⟩
    · have absentGood (f : List Col) (hf : f ∈ ds) (ha : z ∉ f) : Good ns old f := by
        refine ⟨?_,(hd f hf).2⟩
        intro w hw
        exact (List.mem_cons.mp ((hd f hf).1 w hw)).resolve_left (fun e => ha (e ▸ hw))
      by_cases used : ∃ f ∈ ds, z ∈ f
      · let keep := ds.filter (fun f => decide (z ∉ f))
        obtain ⟨f,hf,hzf⟩ := used
        have shorter : keep.length < ds.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨f,hf,by simp [hzf]⟩
        have goods : ∀ f ∈ keep ++ args, Good ns old f := by
          intro g hg
          rcases List.mem_append.mp hg with hk | ha
          · exact absentGood g (List.mem_filter.mp hk).1 (of_decide_eq_true (List.mem_filter.mp hk).2)
          · refine ⟨allowed g ha,?_⟩
            intro n hn
            cases hv : meet g n with
            | false => rfl
            | true =>
              have hit : joinTerms args n = true := List.any_eq_true.mpr ⟨g,ha,hv⟩
              exact False.elim (dirt ((u n hn).symm.trans (by simpa [hz] using hit)))
        obtain ⟨us,hu,good,cover⟩ := ind (keep ++ args) goods
        refine ⟨us,?_,good,?_⟩
        · simp [dirt] at ⊢
          rw [List.length_append] at hu
          omega
        · intro x hx
          obtain ⟨g,hg,hit⟩ := List.any_eq_true.mp hx
          apply cover
          apply List.any_eq_true.mpr
          by_cases present : z ∈ g
          · have v := List.all_eq_true.mp hit z present
            rw [hz] at v
            obtain ⟨a,ha,active⟩ := List.any_eq_true.mp v
            exact ⟨a,List.mem_append_right _ ha,active⟩
          · exact ⟨g,List.mem_append_left _ (List.mem_filter.mpr ⟨hg,decide_eq_true present⟩),hit⟩
      · obtain ⟨us,hu,hg,hc⟩ := ind ds (fun f hf => absentGood f hf (fun h => used ⟨f,hf,h⟩))
        exact ⟨us,by simp [dirt]; omega,hg,hc⟩
private theorem packing (k : Nat) (ps ns : List Nat)
    (obs : ∀ i j : Fin k, i ≠ j → ns.any (fun n =>
      let common := ps.getD i.val 0 &&& ps.getD j.val 0
      decide (common &&& n = common)) = true)
    (ds : List (List Col)) (hd : ∀ f ∈ ds, Good ns (inputs width) f)
    (hits : ∀ i : Fin k, joinTerms ds (ps.getD i.val 0) = true) : k ≤ ds.length := by
  classical
  have choices (i : Fin k) : ∃ a : Fin ds.length, meet ds[a] (ps.getD i.val 0) = true := by
    obtain ⟨f,hf,h⟩ := List.any_eq_true.mp (hits i)
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hf
    exact ⟨⟨j,hj⟩,by simpa [eq] using h⟩
  choose tag hit using choices
  have inj : Function.Injective tag := by
    intro i j eq
    by_contra dist
    obtain ⟨n,hn,hbits⟩ := List.any_eq_true.mp (obs i j dist)
    have hj := hit j
    rw [← eq] at hj
    have g := hd ds[tag i] (List.getElem_mem _)
    have bad : meet ds[tag i] n = true := by
      apply List.all_eq_true.mpr
      intro w hw
      have hm : w = zero ∨ w ∈ (List.range width).map (fun j x => Nat.testBit x j) :=
        List.mem_cons.mp (g.1 w hw)
      rcases hm with rfl | hm
      · exact False.elim (Bool.noConfusion (List.all_eq_true.mp (hit i) _ hw : false = true))
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
      have x := List.all_eq_true.mp (hit i) _ hw
      have y := List.all_eq_true.mp hj _ hw
      have e := congrArg (fun a : Nat => a.testBit b) (of_decide_eq_true hbits)
      simpa only [Nat.testBit_and,x,y,Bool.true_and] using e
    exact Bool.noConfusion (bad.symm.trans (g.2 n hn))
  simpa using Fintype.card_le_of_injective tag inj

private theorem required {positives pivots : List Nat} {outs bank fs : List Col} (ht : trace width outs bank) (hf : legal bank fs)
    (hp : ∀ p ∈ positives, meet fs p = true) (hn : ∀ n ∈ pivots, meet fs n = false)
    (ns ps : List Nat) (k pivot : Nat) (sub : ∀ n ∈ ns, n ∈ pivots)
    (inc : ∀ i : Fin k, ps.getD i.val 0 ∈ positives)
    (obs : ∀ i j : Fin k, i ≠ j → ns.any (fun n =>
      let common := ps.getD i.val 0 &&& ps.getD j.val 0
      decide (common &&& n = common)) = true)
    (uniform : ∀ w ∈ outs, ∀ n ∈ ns, w n = w pivot) :
    k ≤ 1 + (outs.filter (fun w => !(w pivot))).length := by
  obtain ⟨us,bound,good,cover⟩ := pull ns pivot outs bank ht uniform [fs] (by
    intro f h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨hf,fun n hm => hn n (sub n hm)⟩)
  have ub := packing k ps ns obs us good (fun i => cover _ (List.any_eq_true.mpr ⟨fs,by simp,hp _ (inc i)⟩))
  exact ub.trans (by simpa using bound)
open PEqualNP.CircuitLowerBounds

private def values (ws : List (List Col)) (x : Nat) := ws.map (fun f => meet f x)
private def step (vs : List Bool) (g : Gate) :=
  vs ++ [g.op.eval (g.inputs.map fun i => vs.getD i false)]
private def isOr (g : Gate) := match g.op with | .or => true | _ => false

private theorem readVal (ws : List (List Col)) (i x : Nat) :
    (values ws x).getD i false = meet (ws.getD i [zero]) x := by
  by_cases h : i < ws.length <;>
    simp [values,List.getD_eq_getElem?_getD,h,meet,zero]

private theorem readLegal {ws : List (List Col)} {bank : List Col}
    (hz : zero ∈ bank) (hw : ∀ f ∈ ws, legal bank f) (i : Nat) :
    legal bank (ws.getD i [zero]) := by
  by_cases h : i < ws.length
  · simpa [List.getD_eq_getElem?_getD,List.getD_getElem?,h] using hw ws[i] (List.getElem_mem h)
  · simpa [List.getD_eq_getElem?_getD,List.getD_getElem?,h,legal] using hz

private theorem simulate (gs : List Gate) (outs bank : List Col) (ws : List (List Col))
    (mono : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (tr : trace width outs bank) (hz : zero ∈ bank) (hw : ∀ f ∈ ws, legal bank f) :
    ∃ os bs vs, trace width os bs ∧ zero ∈ bs ∧ (∀ f ∈ vs, legal bs f) ∧
      os.length = outs.length + (gs.filter isOr).length ∧
      ∀ x, gs.foldl step (values ws x) = values vs x := by
  induction gs generalizing outs bank ws with
  | nil => exact ⟨outs,bank,ws,tr,hz,hw,by simp,fun _ => rfl⟩
  | cons g gs ih =>
    have rest := fun k (hk : k ∈ gs) => mono k (List.mem_cons_of_mem _ hk)
    obtain ⟨op,arity⟩ := mono g (by simp)
    let args := g.inputs.map (fun i => ws.getD i [zero])
    have ha : ∀ a ∈ args, legal bank a := by
      intro a hm
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      exact readLegal hz hw i
    have operands (x : Nat) : g.inputs.map (fun i => (values ws x).getD i false) =
        args.map (fun f => meet f x) := by
      simp only [args,List.map_map,Function.comp_def,readVal]
    rcases op with hand | hor
    · have legalNew : legal bank args.flatten := by
        intro w h
        obtain ⟨f,hf,hm⟩ := List.mem_flatten.mp h
        exact ha f hf w hm
      have hw' : ∀ f ∈ ws ++ [args.flatten], legal bank f := by
        intro f hf
        rcases List.mem_append.mp hf with hold | hnew
        · exact hw f hold
        · obtain rfl := List.mem_singleton.mp hnew
          exact legalNew
      obtain ⟨os,bs,vs,ht,hz',hw'',hl,eval⟩ := ih outs bank (ws ++ [args.flatten]) rest tr hz hw'
      refine ⟨os,bs,vs,ht,hz',hw'',by simpa [isOr,hand] using hl,?_⟩
      intro x
      have e : step (values ws x) g = values (ws ++ [args.flatten]) x := by
        unfold step
        rw [operands,hand]
        simp [values,GateOp.eval,meet,List.all_map]
      simpa only [List.foldl_cons,e] using eval x
    · let z := joinTerms args
      have ht : trace width (z :: outs) (z :: bank) :=
        ⟨bank,args,tr,by simpa [args] using arity,ha,rfl,rfl⟩
      have hw' : ∀ f ∈ ws ++ [[z]], legal (z :: bank) f := by
        intro f h
        rcases List.mem_append.mp h with hold | hnew
        · exact fun w hm => List.mem_cons_of_mem _ (hw f hold w hm)
        · obtain rfl := List.mem_singleton.mp hnew
          simp [legal]
      obtain ⟨os,bs,vs,ht',hz',hw'',hl,eval⟩ :=
        ih (z :: outs) (z :: bank) (ws ++ [[z]]) rest ht (by simp [hz]) hw'
      refine ⟨os,bs,vs,ht',hz',hw'',?_,?_⟩
      · simp [isOr,hor] at hl ⊢
        omega
      · intro x
        have e : step (values ws x) g = values (ws ++ [[z]]) x := by
          unfold step
          rw [operands,hor]
          simp [values,GateOp.eval,z,joinTerms,meet,List.any_map]
        simpa only [List.foldl_cons,e] using eval x

end PEqualNP.Research.PlaneGrant1889TriangleOptimumPacking.Core
open PEqualNP.Research.PlaneGrant1889TriangleOptimumPacking.Core in
theorem PEqualNP.Research.PlaneGrant1889TriangleOptimumPacking : ∀ (width k : Nat) (positives pivots : List Nat),
  let packed := fun (ns : List Nat) (m : Nat) => ∃ ps : List Nat,
    (∀ i : Fin m, ps.getD i.val 0 ∈ positives) ∧
    (∀ i j : Fin m, i ≠ j → ns.any (fun n =>
      let common := ps.getD i.val 0 &&& ps.getD j.val 0
      decide (common &&& n = common)) = true)
  pivots ≠ [] → (∀ n ∈ pivots, packed [n] k) → packed pivots (k + 1) →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
  (∀ p ∈ positives, C.eval ((List.range width).map (fun j => p.testBit j)) = true) →
  (∀ n ∈ pivots, C.eval ((List.range width).map (fun j => n.testBit j)) = false) →
  k ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  intro width k positives pivots
  dsimp only
  intro nonempty singles joint C mono hp hn
  let ws : List (List Col) := (List.range width).map (fun j => [fun x => x.testBit j])
  have initial : ∀ f ∈ ws, legal (inputs width) f := by
    intro f hf w hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    obtain rfl := List.mem_singleton.mp hw
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
  obtain ⟨os,bs,vs,ht,hz,hw,hl,he⟩ := simulate C.gates [] (inputs width) ws
    (fun g hg => ⟨by simpa using (mono g hg).1,(mono g hg).2⟩) rfl (by simp [inputs]) initial
  have eqv (x : Nat) : C.eval ((List.range width).map (fun j => x.testBit j)) =
      meet (vs.getD C.output [zero]) x := by
    have e := he x
    have ini : values ws x = (List.range width).map (fun j => x.testBit j) := by
      simp [values,ws,List.map_map,meet,Function.comp_def]
    rw [ini] at e
    unfold PEqualNP.CircuitLowerBounds.Circuit.eval
    change (C.gates.foldl step _).getD C.output false = _
    rw [e,readVal]
  have pos := fun p h => (eqv p).symm.trans (hp p h)
  have neg := fun n h => (eqv n).symm.trans (hn n h)
  have req := required ht (readLegal hz hw C.output) pos neg
  have bound : k ≤ os.length := by
    by_contra small
    have forced (n : Nat) (hn' : n ∈ pivots) (w : Col) (hw' : w ∈ os) : w n = false := by
      obtain ⟨ps,inc,obs⟩ := singles n hn'
      have h := req [n] ps k n (by simpa using hn') inc obs (by simp)
      cases v : w n with
      | false => rfl
      | true =>
        have lt : (os.filter (fun a => !(a n))).length < os.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨w,hw',by simp [v]⟩
        omega
    obtain ⟨pivot,hpivot⟩ := List.exists_mem_of_ne_nil pivots nonempty
    obtain ⟨ps,inc,obs⟩ := joint
    have lower := req pivots ps (k+1) pivot (fun _ h => h) inc obs (by
      intro w hw' n hn'
      rw [forced n hn' w hw',forced pivot hpivot w hw'])
    have le := List.length_filter_le (fun w : Col => !(w pivot)) os
    omega
  rw [hl] at bound
  have eqOp : isOr = (fun g : PEqualNP.CircuitLowerBounds.Gate =>
      PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op) := by
    funext g
    cases g with
    | mk op args => cases op <;> rfl
  rw [eqOp] at bound
  simpa only [List.length_nil,Nat.zero_add] using bound


/-! A triangle of pairwise OR obstructions requires two binary AND gates. -/
namespace PEqualNP.Research.PlaneTriangleAndBound.Core
open PEqualNP.CircuitLowerBounds
private def step (u : List Bool) (g : Gate) :=
  u ++ [g.op.eval (g.inputs.map fun i => u.getD i false)]
private def dom (u a b : List Bool) :=
  u.length = a.length ∧ u.length = b.length ∧
  ∀ i, u.getD i false = true → a.getD i false = true ∨ b.getD i false = true
private def val (x : List Bool) (g : Gate) :=
  g.op.eval (g.inputs.map fun i => x.getD i false)
private abbrev isAnd (g : Gate) := match g.op with | .and => true | _ => false

private theorem extend {u a b} (g : Gate) (h : dom u a b)
    (hg : val u g = true → val a g = true ∨ val b g = true) :
    dom (step u g) (step a g) (step b g) := by
  obtain ⟨ha,hb,h⟩ := h
  refine ⟨by simp [step,ha],by simp [step,hb],?_⟩
  intro i
  by_cases hi : i < u.length
  · simpa only [step,List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ (ha ▸ hi),
        List.getD_append _ _ _ _ (hb ▸ hi)] using h i
  · unfold step
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega),← ha,← hb]
    cases i - u.length with
    | succ j => simp
    | zero => exact hg

private theorem orStep {u a b} (g : Gate) (ho : g.op = .or) (h : dom u a b) :
    dom (step u g) (step a g) (step b g) := by
  apply extend g h
  simp only [val,ho,GateOp.eval,List.any_map,List.any_eq_true,Function.comp_def,id_eq]
  rintro ⟨j,hj,yes⟩
  rcases h.2.2 j yes with l | r
  · exact Or.inl ⟨j,hj,l⟩
  · exact Or.inr ⟨j,hj,r⟩

private theorem andStep {u a b} (g : Gate) (ho : g.op = .and) (arity : g.inputs.length ≤ 2)
    (h : dom u a b) (eq : a.getD (g.inputs.headD 0) false = b.getD (g.inputs.headD 0) false) :
    dom (step u g) (step a g) (step b g) := by
  apply extend g h
  cases args : g.inputs with
  | nil => simp [val,ho,args,GateOp.eval]
  | cons i tail =>
    simp [args] at eq
    cases hh : tail with
    | nil => simpa [val,ho,args,hh,GateOp.eval] using h.2.2 i
    | cons j more =>
      cases more with
      | cons _ _ => simp [args,hh] at arity
      | nil =>
        simp [val,ho,args,hh,GateOp.eval]
        intro ui uj
        have ai : a.getD i false = true := (h.2.2 i ui).elim id (eq.trans ·)
        exact (h.2.2 j uj).imp (fun v => ⟨ai,v⟩) (fun v => ⟨eq.symm.trans ai,v⟩)

private theorem tailOr (gs : List Gate) (ops : ∀ g ∈ gs, g.op = .or) {u a b} (h : dom u a b) :
    dom (gs.foldl step u) (gs.foldl step a) (gs.foldl step b) := by
  induction gs generalizing u a b with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun x hx => ops x (List.mem_cons_of_mem _ hx)) (orStep g (ops g (by simp)) h)

private theorem defense (gs : List Gate)
    (mono : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (budget : (gs.filter isAnd).length ≤ 1) {p q r a b c : List Bool}
    (hp : dom p a b) (hq : dom q b c) (hr : dom r c a) :
    dom (gs.foldl step p) (gs.foldl step a) (gs.foldl step b) ∨
    dom (gs.foldl step q) (gs.foldl step b) (gs.foldl step c) ∨
    dom (gs.foldl step r) (gs.foldl step c) (gs.foldl step a) := by
  induction gs generalizing p q r a b c with
  | nil => exact Or.inl hp
  | cons g gs ih =>
    have rest := fun x (hx : x ∈ gs) => mono x (List.mem_cons_of_mem _ hx)
    obtain ⟨op,arity⟩ := mono g (by simp)
    rcases op with ha | ho
    · have empty : gs.filter isAnd = [] := by simpa [isAnd,ha] using budget
      have ops (x) (hx : x ∈ gs) : x.op = .or := by
        apply (rest x hx).1.resolve_left
        intro hxop
        have mem : x ∈ gs.filter isAnd := List.mem_filter.mpr ⟨hx,by simp [isAnd,hxop]⟩
        simp [empty] at mem
      let col := fun (v : List Bool) => v.getD (g.inputs.headD 0) false
      have pigeon : col a = col b ∨ col b = col c ∨ col c = col a := by
        cases col a <;> cases col b <;> cases col c <;> decide
      rcases pigeon with eq | eq | eq
      · exact Or.inl (tailOr gs ops (andStep g ha arity hp eq))
      · exact Or.inr (Or.inl (tailOr gs ops (andStep g ha arity hq eq)))
      · exact Or.inr (Or.inr (tailOr gs ops (andStep g ha arity hr eq)))
    · exact ih rest (by simpa [isAnd,ho] using budget)
        (orStep g ho hp) (orStep g ho hq) (orStep g ho hr)
end PEqualNP.Research.PlaneTriangleAndBound.Core
open PEqualNP.Research.PlaneTriangleAndBound.Core in
theorem PEqualNP.Research.PlaneTriangleAndBound : ∀ (w : Nat) (p q r a b c : Fin w → Bool),
  (∀ i, p i = true → a i = true ∨ b i = true) →
  (∀ i, q i = true → b i = true ∨ c i = true) →
  (∀ i, r i = true → c i = true ∨ a i = true) →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
  (C.eval (List.ofFn p) = true ∧ C.eval (List.ofFn q) = true ∧ C.eval (List.ofFn r) = true) →
  (C.eval (List.ofFn a) = false ∧ C.eval (List.ofFn b) = false ∧ C.eval (List.ofFn c) = false) →
  2 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
    (motive := fun _ => Bool) true false false (fun _ => false) false g.op)).length := by
  intro w p q r a b c hp hq hr C hm pos neg
  have lift {f j k : Fin w → Bool} (h : ∀ i, f i = true → j i = true ∨ k i = true) :
      dom (List.ofFn f) (List.ofFn j) (List.ofFn k) := by
    refine ⟨by simp,by simp,?_⟩
    intro i
    by_cases hi : i < w
    · simpa [List.getD_eq_getElem?_getD,hi] using h ⟨i,hi⟩
    · simp [List.getD_eq_getElem?_getD,hi]
  have same : isAnd = (fun g : PEqualNP.CircuitLowerBounds.Gate =>
      PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool)
        true false false (fun _ => false) false g.op) := by
    funext g
    cases g with | mk op _ => cases op <;> rfl
  rw [← same]
  by_contra h
  have ds := defense C.gates (fun g hg => ⟨by simpa using (hm g hg).1,(hm g hg).2⟩)
    (by omega) (lift hp) (lift hq) (lift hr)
  rcases ds with d | d | d
  · have bad := d.2.2 C.output pos.1
    change C.eval _ = true ∨ C.eval _ = true at bad
    simp [neg.1,neg.2.1] at bad
  · have bad := d.2.2 C.output pos.2.1
    change C.eval _ = true ∨ C.eval _ = true at bad
    simp [neg.2.1,neg.2.2] at bad
  · have bad := d.2.2 C.output pos.2.2
    change C.eval _ = true ∨ C.eval _ = true at bad
    simp [neg.2.2,neg.1] at bad

namespace PEqualNP.Research.PlaneGrant1889TriangleOptimum.Local
open PEqualNP.CircuitLowerBounds
private def ps : List Nat := [1140858881, 1140858882, 2281709576, 2281710080, 8796160147458, 8800388005892, 8796093038608, 8796093039616, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 69632, 2818102657025, 2748779200528, 2748779200544, 7146825711744, 8796160393218, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 7146826104960, 2748913811968, 3298670149640, 7696582443136, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 4198400, 137514450945, 4303355968, 8389632, 8390656, 3307208704002, 7696598171776, 3298551662592, 3298551664640, 274978570241, 38688260100, 33554688, 33558528]
private def ns : List Nat := [3870773383746]
private theorem orBound (C : PEqualNP.CircuitLowerBounds.Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ ps, C.eval ((List.range 44).map (fun j => p.testBit j)) = true)
    (hn : ∀ n ∈ ns, C.eval ((List.range 44).map (fun j => n.testBit j)) = false) :
    18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  apply PEqualNP.Research.PlaneGrant1889TriangleOptimumPacking 44 18 ps ns (by decide) _ _ C mono hp hn
  · intro n hm
    simp only [ns,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl
    · exact ⟨[33558528, 3298551664640, 4303355968, 4198400, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 7696582443136, 2748779200528, 2818102657025, 69632, 34816, 2748779200544, 3298670149640, 21474869252, 8796160147458], by decide, by decide⟩
  · exact ⟨[33558528, 3298551664640, 4303355968, 4198400, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 7696582443136, 2748779200528, 2818102657025, 69632, 34816, 2748779200544, 3298670149640, 21474869252, 8796160147458, 2281710080], by decide, by decide⟩
private def witness : Circuit := ⟨[⟨.and, [11, 15]⟩, ⟨.and, [12, 25]⟩, ⟨.or, [44, 45]⟩, ⟨.or, [46, 2]⟩, ⟨.or, [47, 3]⟩, ⟨.or, [48, 5]⟩, ⟨.or, [49, 16]⟩, ⟨.or, [50, 0]⟩, ⟨.or, [51, 4]⟩, ⟨.or, [52, 18]⟩, ⟨.or, [53, 19]⟩, ⟨.or, [54, 8]⟩, ⟨.or, [55, 10]⟩, ⟨.or, [56, 21]⟩, ⟨.or, [57, 22]⟩, ⟨.or, [58, 23]⟩, ⟨.or, [59, 24]⟩, ⟨.or, [60, 13]⟩, ⟨.or, [61, 7]⟩, ⟨.or, [62, 14]⟩], 63⟩
private theorem test0 : witness.eval ((List.range 44).map (fun j => (1140858881 : Nat).testBit j)) = true := by decide
private theorem test1 : witness.eval ((List.range 44).map (fun j => (1140858882 : Nat).testBit j)) = true := by decide
private theorem test2 : witness.eval ((List.range 44).map (fun j => (2281709576 : Nat).testBit j)) = true := by decide
private theorem test3 : witness.eval ((List.range 44).map (fun j => (2281710080 : Nat).testBit j)) = true := by decide
private theorem test4 : witness.eval ((List.range 44).map (fun j => (8796160147458 : Nat).testBit j)) = true := by decide
private theorem test5 : witness.eval ((List.range 44).map (fun j => (8800388005892 : Nat).testBit j)) = true := by decide
private theorem test6 : witness.eval ((List.range 44).map (fun j => (8796093038608 : Nat).testBit j)) = true := by decide
private theorem test7 : witness.eval ((List.range 44).map (fun j => (8796093039616 : Nat).testBit j)) = true := by decide
private theorem test8 : witness.eval ((List.range 44).map (fun j => (21474869252 : Nat).testBit j)) = true := by decide
private theorem test9 : witness.eval ((List.range 44).map (fun j => (402685960 : Nat).testBit j)) = true := by decide
private theorem test10 : witness.eval ((List.range 44).map (fun j => (32800 : Nat).testBit j)) = true := by decide
private theorem test11 : witness.eval ((List.range 44).map (fun j => (34816 : Nat).testBit j)) = true := by decide
private theorem test12 : witness.eval ((List.range 44).map (fun j => (134283272 : Nat).testBit j)) = true := by decide
private theorem test13 : witness.eval ((List.range 44).map (fun j => (65552 : Nat).testBit j)) = true := by decide
private theorem test14 : witness.eval ((List.range 44).map (fun j => (4295032896 : Nat).testBit j)) = true := by decide
private theorem test15 : witness.eval ((List.range 44).map (fun j => (69632 : Nat).testBit j)) = true := by decide
private theorem test16 : witness.eval ((List.range 44).map (fun j => (2818102657025 : Nat).testBit j)) = true := by decide
private theorem test17 : witness.eval ((List.range 44).map (fun j => (2748779200528 : Nat).testBit j)) = true := by decide
private theorem test18 : witness.eval ((List.range 44).map (fun j => (2748779200544 : Nat).testBit j)) = true := by decide
private theorem test19 : witness.eval ((List.range 44).map (fun j => (7146825711744 : Nat).testBit j)) = true := by decide
private theorem test20 : witness.eval ((List.range 44).map (fun j => (8796160393218 : Nat).testBit j)) = true := by decide
private theorem test21 : witness.eval ((List.range 44).map (fun j => (262176 : Nat).testBit j)) = true := by decide
private theorem test22 : witness.eval ((List.range 44).map (fun j => (4295229504 : Nat).testBit j)) = true := by decide
private theorem test23 : witness.eval ((List.range 44).map (fun j => (262400 : Nat).testBit j)) = true := by decide
private theorem test24 : witness.eval ((List.range 44).map (fun j => (2753074561028 : Nat).testBit j)) = true := by decide
private theorem test25 : witness.eval ((List.range 44).map (fun j => (2753074561088 : Nat).testBit j)) = true := by decide
private theorem test26 : witness.eval ((List.range 44).map (fun j => (7146826104960 : Nat).testBit j)) = true := by decide
private theorem test27 : witness.eval ((List.range 44).map (fun j => (2748913811968 : Nat).testBit j)) = true := by decide
private theorem test28 : witness.eval ((List.range 44).map (fun j => (3298670149640 : Nat).testBit j)) = true := by decide
private theorem test29 : witness.eval ((List.range 44).map (fun j => (7696582443136 : Nat).testBit j)) = true := by decide
private theorem test30 : witness.eval ((List.range 44).map (fun j => (3298535932160 : Nat).testBit j)) = true := by decide
private theorem test31 : witness.eval ((List.range 44).map (fun j => (3298535932928 : Nat).testBit j)) = true := by decide
private theorem test32 : witness.eval ((List.range 44).map (fun j => (2097168 : Nat).testBit j)) = true := by decide
private theorem test33 : witness.eval ((List.range 44).map (fun j => (2097408 : Nat).testBit j)) = true := by decide
private theorem test34 : witness.eval ((List.range 44).map (fun j => (136315392 : Nat).testBit j)) = true := by decide
private theorem test35 : witness.eval ((List.range 44).map (fun j => (2099200 : Nat).testBit j)) = true := by decide
private theorem test36 : witness.eval ((List.range 44).map (fun j => (4194336 : Nat).testBit j)) = true := by decide
private theorem test37 : witness.eval ((List.range 44).map (fun j => (138412544 : Nat).testBit j)) = true := by decide
private theorem test38 : witness.eval ((List.range 44).map (fun j => (4195328 : Nat).testBit j)) = true := by decide
private theorem test39 : witness.eval ((List.range 44).map (fun j => (4198400 : Nat).testBit j)) = true := by decide
private theorem test40 : witness.eval ((List.range 44).map (fun j => (137514450945 : Nat).testBit j)) = true := by decide
private theorem test41 : witness.eval ((List.range 44).map (fun j => (4303355968 : Nat).testBit j)) = true := by decide
private theorem test42 : witness.eval ((List.range 44).map (fun j => (8389632 : Nat).testBit j)) = true := by decide
private theorem test43 : witness.eval ((List.range 44).map (fun j => (8390656 : Nat).testBit j)) = true := by decide
private theorem test44 : witness.eval ((List.range 44).map (fun j => (3307208704002 : Nat).testBit j)) = true := by decide
private theorem test45 : witness.eval ((List.range 44).map (fun j => (7696598171776 : Nat).testBit j)) = true := by decide
private theorem test46 : witness.eval ((List.range 44).map (fun j => (3298551662592 : Nat).testBit j)) = true := by decide
private theorem test47 : witness.eval ((List.range 44).map (fun j => (3298551664640 : Nat).testBit j)) = true := by decide
private theorem test48 : witness.eval ((List.range 44).map (fun j => (274978570241 : Nat).testBit j)) = true := by decide
private theorem test49 : witness.eval ((List.range 44).map (fun j => (38688260100 : Nat).testBit j)) = true := by decide
private theorem test50 : witness.eval ((List.range 44).map (fun j => (33554688 : Nat).testBit j)) = true := by decide
private theorem test51 : witness.eval ((List.range 44).map (fun j => (33558528 : Nat).testBit j)) = true := by decide
private theorem test52 : witness.eval ((List.range 44).map (fun j => (3870773383746 : Nat).testBit j)) = false := by decide
private theorem test53 : witness.eval ((List.range 44).map (fun j => (3905166672450 : Nat).testBit j)) = false := by decide
private theorem test54 : witness.eval ((List.range 44).map (fun j => (3887718337090 : Nat).testBit j)) = false := by decide
private def bits (x : Nat) (i : Fin 44) := x.testBit i.val
private theorem encode (x : Nat) : List.ofFn (bits x) = (List.range 44).map x.testBit := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map,List.length_range]
  · intro i h1 h2
    simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range,bits]
end PEqualNP.Research.PlaneGrant1889TriangleOptimum.Local
open PEqualNP.Research.PlaneGrant1889TriangleOptimum.Local in
theorem PEqualNP.Research.PlaneGrant1889TriangleOptimum : let pos : List Nat := [1140858881, 1140858882, 2281709576, 2281710080, 8796160147458, 8800388005892, 8796093038608, 8796093039616, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 69632, 2818102657025, 2748779200528, 2748779200544, 7146825711744, 8796160393218, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 7146826104960, 2748913811968, 3298670149640, 7696582443136, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 4198400, 137514450945, 4303355968, 8389632, 8390656, 3307208704002, 7696598171776, 3298551662592, 3298551664640, 274978570241, 38688260100, 33554688, 33558528]
  let neg : List Nat := [3870773383746, 3905166672450, 3887718337090]
  let separates := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (∀ x ∈ pos, C.eval ((List.range 44).map (fun j => x.testBit j)) = true) ∧
    (∀ x ∈ neg, C.eval ((List.range 44).map (fun j => x.testBit j)) = false)
  (∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
    separates D ∧ D.gates.length = 20) ∧
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → separates C →
    18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length ∧ 2 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) true false false (fun _ => false) false g.op)).length ∧ 20 ≤ C.gates.length := by
  intro pos neg sep
  constructor
  · refine ⟨witness, ?_, ⟨?_, ?_⟩, rfl⟩
    · unfold PEqualNP.MetaComplexity.Monotone2
      simp [witness]
    · simp only [pos,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨test0, test1, test2, test3, test4, test5, test6, test7, test8, test9, test10, test11, test12, test13, test14, test15, test16, test17, test18, test19, test20, test21, test22, test23, test24, test25, test26, test27, test28, test29, test30, test31, test32, test33, test34, test35, test36, test37, test38, test39, test40, test41, test42, test43, test44, test45, test46, test47, test48, test49, test50, test51⟩
    · simp only [neg,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨test52, test53, test54⟩
  · intro C hm h
    obtain ⟨hp,hn⟩ := h
    have ho := orBound C hm hp (by intro n mem; simp [ns] at mem; subst n; exact hn _ (by decide))
    have ha := PEqualNP.Research.PlaneTriangleAndBound 44 (bits 33558528) (bits 34816) (bits 34816) (bits 3870773383746) (bits 3905166672450) (bits 3887718337090) (by decide) (by decide) (by decide) C hm
      (by simp only [encode]; exact ⟨hp _ (by decide),hp _ (by decide),hp _ (by decide)⟩)
      (by simp only [encode]; exact ⟨hn _ (by decide),hn _ (by decide),hn _ (by decide)⟩)
    have cap : (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length + (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) true false false (fun _ => false) false g.op)).length ≤ C.gates.length := by
      generalize C.gates = gs
      induction gs with
      | nil => simp
      | cons g gs ih =>
        cases g with
        | mk op args => cases op <;> simp at * <;> omega
    exact ⟨ho,ha,by omega⟩
