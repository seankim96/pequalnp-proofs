import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! For the case-35 prefix, any number of auxiliary inputs true on both pivot rows
    leaves an eighteen-OR lower bound for native monotone continuations. -/
namespace PEqualNP.Research.PlaneGrant1599CommonTrue.Core
abbrev Col := Nat → Bool
def meet (fs : List Col) : Col := fun x => fs.all (fun w => w x)
def joinTerms (ds : List (List Col)) : Col := fun x => ds.any (fun fs => meet fs x)
def legal (bank fs : List Col) : Prop := ∀ w ∈ fs, w ∈ bank
def zero : Col := fun _ => false
def inputs : List Col := zero :: (List.range 43).map (fun j x => Nat.testBit x j)
def trace (outs : List Col) : List Col → Prop :=
  List.rec (fun bank => bank = inputs) (fun z _ prev bank =>
    ∃ old : List Col, ∃ args : List (List Col), prev old ∧ args.length ≤ 2 ∧
      (∀ fs ∈ args, legal old fs) ∧ z = joinTerms args ∧ bank = z :: old) outs
def positives : List Nat := [1140858881, 1140858882, 2281709576, 2281710080, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 69632, 2818102657025, 2748779200528, 2748779200544, 7146825711744, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 7146826104960, 2748913811968, 3298670149640, 7696582443136, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 4198400, 137514450945, 4303355968, 8389632, 8390656, 3307208704002, 7696598171776, 3298551662592, 3298551664640, 274978570241, 38688260100, 33554688, 33558528]
def pivots : List Nat := [3848513781785, 3303054262345]
private def Good (ns : List Nat) (bank fs : List Col) :=
  legal bank fs ∧ ∀ n ∈ ns, meet fs n = false

private theorem pull (ns : List Nat) (pivot : Nat) (outs : List Col) :
    ∀ bank, trace outs bank →
    (∀ w ∈ outs, ∀ n ∈ ns, w n = w pivot) →
    ∀ ds : List (List Col), (∀ f ∈ ds, Good ns bank f) →
    ∃ us : List (List Col), us.length ≤ ds.length + (outs.filter (fun w => !(w pivot))).length ∧
      (∀ f ∈ us, Good ns inputs f) ∧ ∀ x, joinTerms ds x = true → joinTerms us x = true := by
  classical
  induction outs with
  | nil =>
    intro bank h _ ds hd
    change bank = inputs at h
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
    (ds : List (List Col)) (hd : ∀ f ∈ ds, Good ns inputs f)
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
      have hm : w = zero ∨ w ∈ (List.range 43).map (fun j x => Nat.testBit x j) :=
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

private theorem required {outs bank fs : List Col} (ht : trace outs bank) (hf : legal bank fs)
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
private def pack0 : List Nat := [274978570241, 3298551662592, 137514450945, 3298551664640, 4195328, 2097168, 3298670149640, 138412544, 7696598171776, 262400, 2753074561088, 4194336, 3307208704002, 2748779200528, 65552, 402685960, 16400, 2281709576]
private def pack1 : List Nat := [274978570241, 7696598171776, 4303355968, 3298551664640, 4194336, 3298551662592, 138412544, 2097408, 3298670149640, 4295229504, 2753074561088, 4295032896, 402685960, 4195328, 2097168, 4294983684, 3307208704002, 2281709576]
private def pack2 : List Nat := [274978570241, 4303355968, 3298551664640, 3298551662592, 2097168, 3298670149640, 138412544, 7696598171776, 2753074561088, 2097408, 4295229504, 4194336, 2748779200528, 4295032896, 402685960, 4195328, 16400, 4294983684, 3307208704002]
private theorem normalized : ∀ (outs bank fs : List Col), trace outs bank → legal bank fs →
  (∀ p ∈ positives, meet fs p = true) → (∀ n ∈ pivots, meet fs n = false) →
  18 ≤ outs.length := by
  intro outs bank fs ht hf hp hn
  by_contra small
  have short : outs.length ≤ 17 := by omega
  have forced (n : Nat) (h : 18 ≤ 1 + (outs.filter (fun w => !(w n))).length) :
      ∀ w ∈ outs, w n = false := by
    intro w hw
    cases v : w n with
    | false => rfl
    | true =>
      have lt : (outs.filter (fun w => !(w n))).length < outs.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨w,hw,by simp [v]⟩
      omega
  have h₁ := forced 3848513781785 (required ht hf hp hn [3848513781785] pack0 18 3848513781785
    (by decide) (by decide) (by decide) (by simp))
  have h₂ := forced 3303054262345 (required ht hf hp hn [3303054262345] pack1 18 3303054262345
    (by decide) (by decide) (by decide) (by simp))
  have lower := required ht hf hp hn pivots pack2 19 3848513781785 (by simp) (by decide) (by decide) (by
    intro w hw n hm
    simp only [pivots,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · rfl
    · rw [h₁ w hw,h₂ w hw])
  have le := List.length_filter_le (fun w : Col => !(w 3848513781785)) outs
  omega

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
    (tr : trace outs bank) (hz : zero ∈ bank) (hw : ∀ f ∈ ws, legal bank f) :
    ∃ os bs vs, trace os bs ∧ zero ∈ bs ∧ (∀ f ∈ vs, legal bs f) ∧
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
      have ht : trace (z :: outs) (z :: bank) :=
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

private def below (u v : List Bool) :=
  u.length = v.length ∧ ∀ i, u.getD i false = true → v.getD i false = true

private theorem snoc {u v : List Bool} (h : below u v) {a b : Bool}
    (ab : a = true → b = true) : below (u ++ [a]) (v ++ [b]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  by_cases hi : i < u.length
  · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (h.1 ▸ hi)]
    exact h.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by rw [← h.1]; omega), ← h.1]
    cases i - u.length with
    | zero => exact ab
    | succ j => simp

private theorem run (gs : List Gate) (mono : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {u v : List Bool} (h : below u v) : below (gs.foldl step u) (gs.foldl step v) := by
  induction gs generalizing u v with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun e he => mono e (List.mem_cons_of_mem _ he))
    apply snoc h
    rcases mono g (by simp) with op | op
    · simp only [op, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_def, id_eq]
      exact fun all i hi => h.2 i (all i hi)
    · simp only [op, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_def, id_eq]
      exact fun ⟨i,hi,yes⟩ => ⟨i,hi,h.2 i yes⟩

private theorem optimistic (xs ys : List Bool) :
    below (xs ++ ys) (xs ++ List.replicate ys.length true) := by
  refine ⟨by simp, ?_⟩
  intro i hi
  by_cases lt : i < xs.length
  · simpa only [List.getD_append _ _ _ _ lt] using hi
  · rw [List.getD_append_right _ _ _ _ (by omega)] at hi ⊢
    by_cases inBounds : i - xs.length < ys.length
    · simp [List.getD_eq_getElem?_getD,inBounds]
    · rw [List.getD_eq_default _ _ (by omega)] at hi
      contradiction

end PEqualNP.Research.PlaneGrant1599CommonTrue.Core
open PEqualNP.Research.PlaneGrant1599CommonTrue.Core in
theorem PEqualNP.Research.PlaneGrant1599CommonTrue : ∀ (extra : List (Nat → Bool)), (∀ n ∈ pivots, ∀ f ∈ extra, f n = true) →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
  (∀ p ∈ positives, C.eval (((List.range 43).map (fun j => p.testBit j)) ++ extra.map (fun f => f p)) = true) →
  (∀ n ∈ pivots, C.eval (((List.range 43).map (fun j => n.testBit j)) ++ extra.map (fun f => f n)) = false) →
  18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  intro extra clean C mono hp hn
  let ws : List (List Col) := (List.range 43).map (fun j => [fun x => x.testBit j]) ++ List.replicate extra.length []
  have legalInit : ∀ f ∈ ws, legal inputs f := by
    intro f hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    · obtain rfl := (List.mem_replicate.mp hm).2
      simp [legal]
  obtain ⟨os,bs,vs,ht,hz,hw,hl,he⟩ := simulate C.gates [] inputs ws
    (fun g hg => ⟨by simpa using (mono g hg).1,(mono g hg).2⟩) rfl (by simp [inputs]) legalInit
  have eqv (x : Nat) : C.eval (((List.range 43).map (fun j => x.testBit j)) ++ List.replicate extra.length true) =
      meet (vs.getD C.output [zero]) x := by
    have e := he x
    have ini : values ws x = (List.range 43).map (fun j => x.testBit j) ++ List.replicate extra.length true := by
      simp [values,ws,List.map_map,meet,Function.comp_def]
    rw [ini] at e
    unfold PEqualNP.CircuitLowerBounds.Circuit.eval
    change (C.gates.foldl step _).getD C.output false = _
    rw [e,readVal]
  have pos (p : Nat) (h : p ∈ positives) :
      C.eval (((List.range 43).map (fun j => p.testBit j)) ++ List.replicate extra.length true) = true := by
    let xs := (List.range 43).map (fun j => p.testBit j)
    let ys : List Bool := extra.map (fun (f : Nat → Bool) => f p)
    have cmp := run C.gates (fun g hg => by simpa using (mono g hg).1) (optimistic xs ys)
    have yes : (C.gates.foldl step (xs ++ ys)).getD C.output false = true := hp p h
    have hi := cmp.2 C.output yes
    change C.eval (xs ++ List.replicate ys.length true) = true at hi
    simpa only [ys,List.length_map] using hi
  have neg (n : Nat) (h : n ∈ pivots) :
      extra.map (fun f => f n) = List.replicate extra.length true := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hlen : i < extra.length := by simpa using hi
      simpa using clean n h extra[i] (List.getElem_mem hlen)
  have bound := normalized os bs _ ht (readLegal hz hw C.output)
    (fun p h => (eqv p).symm.trans (by simpa using pos p h)) (fun n h => (eqv n).symm.trans (by simpa only [neg n h] using hn n h))
  rw [hl] at bound
  have eqOp : isOr = (fun g : PEqualNP.CircuitLowerBounds.Gate =>
      PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op) := by
    funext g
    cases g with
    | mk op args => cases op <;> rfl
  rw [eqOp] at bound
  simpa only [List.length_nil,Nat.zero_add] using bound
