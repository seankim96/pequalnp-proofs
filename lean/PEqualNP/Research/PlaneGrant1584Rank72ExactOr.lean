import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Exact OR complexity on the 52 positive masks and six negative masks of
    case 35, first representative 1584 and second rank 72. -/
namespace PEqualNP.Research.PlaneGrant1584Rank72ExactOr.Core
abbrev Col := Nat → Bool
def meet (fs : List Col) : Col := fun x => fs.all (fun w => w x)
def joinTerms (ds : List (List Col)) : Col := fun x => ds.any (fun fs => meet fs x)
def legal (bank fs : List Col) : Prop := ∀ w ∈ fs, w ∈ bank
def zero : Col := fun _ => false
def inputs : List Col := zero :: (List.range 45).map (fun j x => Nat.testBit x j)
def trace (outs : List Col) : List Col → Prop :=
  List.rec (fun bank => bank = inputs) (fun z _ prev bank =>
    ∃ old : List Col, ∃ args : List (List Col), prev old ∧ args.length ≤ 2 ∧
      (∀ fs ∈ args, legal old fs) ∧ z = joinTerms args ∧ bank = z :: old) outs
def positives : List Nat := [26389419925505, 26389419925506, 26390560776200, 26390560776704, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 17592186114048, 2818102657025, 2748779200528, 2748779200544, 33535104778368, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 33535105171584, 2748913811968, 3298670149640, 34084861509760, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 17592190242816, 137514450945, 4303355968, 8389632, 8390656, 3307208704002, 34084877238400, 3298551662592, 20890737709056, 274978570241, 38688260100, 33554688, 17592219602944]
def pivots : List Nat := [21462959428162, 21445378969670, 21462558871618, 21445519479302, 21441492980226, 21445387358214]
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
      have hm : w = zero ∨ w ∈ (List.range 45).map (fun j x => Nat.testBit x j) :=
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
private def pack0 : List Nat := [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 2818102657025, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 34084861509760]
private theorem normalized : ∀ (outs bank fs : List Col), trace outs bank → legal bank fs →
  (∀ p ∈ positives, meet fs p = true) → (∀ n ∈ pivots, meet fs n = false) →
  17 ≤ outs.length := by
  intro outs bank fs ht hf hp hn
  have needed := required ht hf hp hn [21462959428162] pack0 18 21462959428162
    (by decide) (by decide) (by decide) (by simp)
  have cap := List.length_filter_le (fun w : Col => !(w 21462959428162)) outs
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

private theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
  (∀ p ∈ positives, C.eval ((List.range 45).map (fun j => p.testBit j)) = true) →
  (∀ n ∈ pivots, C.eval ((List.range 45).map (fun j => n.testBit j)) = false) →
  17 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  intro C mono hp hn
  let ws : List (List Col) := (List.range 45).map (fun j => [fun x => x.testBit j])
  have legalInit : ∀ f ∈ ws, legal inputs f := by
    intro f hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  obtain ⟨os,bs,vs,ht,hz,hw,hl,he⟩ := simulate C.gates [] inputs ws
    (fun g hg => ⟨by simpa using (mono g hg).1,(mono g hg).2⟩) rfl (by simp [inputs]) legalInit
  have eqv (x : Nat) : C.eval ((List.range 45).map (fun j => x.testBit j)) =
      meet (vs.getD C.output [zero]) x := by
    have e := he x
    have ini : values ws x = (List.range 45).map (fun j => x.testBit j) := by
      simp [values,ws,List.map_map,meet,Function.comp_def]
    rw [ini] at e
    unfold PEqualNP.CircuitLowerBounds.Circuit.eval
    change (C.gates.foldl step _).getD C.output false = _
    rw [e,readVal]
  have bound := normalized os bs _ ht (readLegal hz hw C.output)
    (fun p h => (eqv p).symm.trans (hp p h)) (fun n h => (eqv n).symm.trans (hn n h))
  rw [hl] at bound
  have eqOp : isOr = (fun g : PEqualNP.CircuitLowerBounds.Gate =>
      PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op) := by
    funext g
    cases g with
    | mk op args => cases op <;> rfl
  rw [eqOp] at bound
  simpa only [List.length_nil,Nat.zero_add] using bound

private def witness : Circuit :=
  ⟨[⟨.and,[2,34]⟩,
    ⟨.and,[9,21]⟩,
    ⟨.and,[6,23]⟩,
    ⟨.or,[43,14]⟩,
    ⟨.or,[48,45]⟩,
    ⟨.or,[49,3]⟩,
    ⟨.or,[50,5]⟩,
    ⟨.or,[51,11]⟩,
    ⟨.or,[52,16]⟩,
    ⟨.or,[53,0]⟩,
    ⟨.or,[54,4]⟩,
    ⟨.or,[55,18]⟩,
    ⟨.or,[56,19]⟩,
    ⟨.or,[57,8]⟩,
    ⟨.or,[58,10]⟩,
    ⟨.or,[59,46]⟩,
    ⟨.or,[60,22]⟩,
    ⟨.or,[61,47]⟩,
    ⟨.or,[62,24]⟩,
    ⟨.or,[63,25]⟩], 64⟩

private def bank0 (x : Nat) : List Bool :=
  [x.testBit 0, x.testBit 1, x.testBit 2, x.testBit 3, x.testBit 4, x.testBit 5, x.testBit 6, x.testBit 7, x.testBit 8, x.testBit 9, x.testBit 10, x.testBit 11, x.testBit 12, x.testBit 13, x.testBit 14, x.testBit 15, x.testBit 16, x.testBit 17, x.testBit 18, x.testBit 19, x.testBit 20, x.testBit 21, x.testBit 22, x.testBit 23, x.testBit 24, x.testBit 25, x.testBit 26, x.testBit 27, x.testBit 28, x.testBit 29, x.testBit 30, x.testBit 31, x.testBit 32, x.testBit 33, x.testBit 34, x.testBit 35, x.testBit 36, x.testBit 37, x.testBit 38, x.testBit 39, x.testBit 40, x.testBit 41, x.testBit 42, x.testBit 43, x.testBit 44]
private theorem startBank (x : Nat) :
    (List.range 45).map (fun j => x.testBit j) = bank0 x := by rfl
private def gateValue0 (x : Nat) : Bool := (x.testBit 2) && ((x.testBit 34) && true)
private def bank1 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x]
private theorem step0 (x : Nat) : step (bank0 x) ⟨.and,[2,34]⟩ = bank1 x := by rfl
private def gateValue1 (x : Nat) : Bool := (x.testBit 9) && ((x.testBit 21) && true)
private def bank2 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x]
private theorem step1 (x : Nat) : step (bank1 x) ⟨.and,[9,21]⟩ = bank2 x := by rfl
private def gateValue2 (x : Nat) : Bool := (x.testBit 6) && ((x.testBit 23) && true)
private def bank3 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x]
private theorem step2 (x : Nat) : step (bank2 x) ⟨.and,[6,23]⟩ = bank3 x := by rfl
private def gateValue3 (x : Nat) : Bool := (x.testBit 43) || ((x.testBit 14) || false)
private def bank4 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x]
private theorem step3 (x : Nat) : step (bank3 x) ⟨.or,[43,14]⟩ = bank4 x := by rfl
private def gateValue4 (x : Nat) : Bool := (gateValue3 x) || ((gateValue0 x) || false)
private def bank5 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x]
private theorem step4 (x : Nat) : step (bank4 x) ⟨.or,[48,45]⟩ = bank5 x := by rfl
private def gateValue5 (x : Nat) : Bool := (gateValue4 x) || ((x.testBit 3) || false)
private def bank6 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x]
private theorem step5 (x : Nat) : step (bank5 x) ⟨.or,[49,3]⟩ = bank6 x := by rfl
private def gateValue6 (x : Nat) : Bool := (gateValue5 x) || ((x.testBit 5) || false)
private def bank7 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x]
private theorem step6 (x : Nat) : step (bank6 x) ⟨.or,[50,5]⟩ = bank7 x := by rfl
private def gateValue7 (x : Nat) : Bool := (gateValue6 x) || ((x.testBit 11) || false)
private def bank8 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x]
private theorem step7 (x : Nat) : step (bank7 x) ⟨.or,[51,11]⟩ = bank8 x := by rfl
private def gateValue8 (x : Nat) : Bool := (gateValue7 x) || ((x.testBit 16) || false)
private def bank9 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x]
private theorem step8 (x : Nat) : step (bank8 x) ⟨.or,[52,16]⟩ = bank9 x := by rfl
private def gateValue9 (x : Nat) : Bool := (gateValue8 x) || ((x.testBit 0) || false)
private def bank10 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x]
private theorem step9 (x : Nat) : step (bank9 x) ⟨.or,[53,0]⟩ = bank10 x := by rfl
private def gateValue10 (x : Nat) : Bool := (gateValue9 x) || ((x.testBit 4) || false)
private def bank11 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x, gateValue10 x]
private theorem step10 (x : Nat) : step (bank10 x) ⟨.or,[54,4]⟩ = bank11 x := by rfl
private def gateValue11 (x : Nat) : Bool := (gateValue10 x) || ((x.testBit 18) || false)
private def bank12 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x, gateValue10 x, gateValue11 x]
private theorem step11 (x : Nat) : step (bank11 x) ⟨.or,[55,18]⟩ = bank12 x := by rfl
private def gateValue12 (x : Nat) : Bool := (gateValue11 x) || ((x.testBit 19) || false)
private def bank13 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x, gateValue10 x, gateValue11 x, gateValue12 x]
private theorem step12 (x : Nat) : step (bank12 x) ⟨.or,[56,19]⟩ = bank13 x := by rfl
private def gateValue13 (x : Nat) : Bool := (gateValue12 x) || ((x.testBit 8) || false)
private def bank14 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x, gateValue10 x, gateValue11 x, gateValue12 x, gateValue13 x]
private theorem step13 (x : Nat) : step (bank13 x) ⟨.or,[57,8]⟩ = bank14 x := by rfl
private def gateValue14 (x : Nat) : Bool := (gateValue13 x) || ((x.testBit 10) || false)
private def bank15 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x, gateValue10 x, gateValue11 x, gateValue12 x, gateValue13 x, gateValue14 x]
private theorem step14 (x : Nat) : step (bank14 x) ⟨.or,[58,10]⟩ = bank15 x := by rfl
private def gateValue15 (x : Nat) : Bool := (gateValue14 x) || ((gateValue1 x) || false)
private def bank16 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x, gateValue10 x, gateValue11 x, gateValue12 x, gateValue13 x, gateValue14 x, gateValue15 x]
private theorem step15 (x : Nat) : step (bank15 x) ⟨.or,[59,46]⟩ = bank16 x := by rfl
private def gateValue16 (x : Nat) : Bool := (gateValue15 x) || ((x.testBit 22) || false)
private def bank17 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x, gateValue10 x, gateValue11 x, gateValue12 x, gateValue13 x, gateValue14 x, gateValue15 x, gateValue16 x]
private theorem step16 (x : Nat) : step (bank16 x) ⟨.or,[60,22]⟩ = bank17 x := by rfl
private def gateValue17 (x : Nat) : Bool := (gateValue16 x) || ((gateValue2 x) || false)
private def bank18 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x, gateValue10 x, gateValue11 x, gateValue12 x, gateValue13 x, gateValue14 x, gateValue15 x, gateValue16 x, gateValue17 x]
private theorem step17 (x : Nat) : step (bank17 x) ⟨.or,[61,47]⟩ = bank18 x := by rfl
private def gateValue18 (x : Nat) : Bool := (gateValue17 x) || ((x.testBit 24) || false)
private def bank19 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x, gateValue10 x, gateValue11 x, gateValue12 x, gateValue13 x, gateValue14 x, gateValue15 x, gateValue16 x, gateValue17 x, gateValue18 x]
private theorem step18 (x : Nat) : step (bank18 x) ⟨.or,[62,24]⟩ = bank19 x := by rfl
private def gateValue19 (x : Nat) : Bool := (gateValue18 x) || ((x.testBit 25) || false)
private def bank20 (x : Nat) : List Bool :=
  bank0 x ++ [gateValue0 x, gateValue1 x, gateValue2 x, gateValue3 x, gateValue4 x, gateValue5 x, gateValue6 x, gateValue7 x, gateValue8 x, gateValue9 x, gateValue10 x, gateValue11 x, gateValue12 x, gateValue13 x, gateValue14 x, gateValue15 x, gateValue16 x, gateValue17 x, gateValue18 x, gateValue19 x]
private theorem step19 (x : Nat) : step (bank19 x) ⟨.or,[63,25]⟩ = bank20 x := by rfl
private def response := gateValue19
private theorem response_eq (x : Nat) :
    witness.eval ((List.range 45).map (fun j => x.testBit j)) = response x := by
  change (witness.gates.foldl step _).getD 64 false = response x
  rw [startBank]
  simp only [witness, List.foldl_cons, List.foldl_nil, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19]
  rfl

private theorem hit : ∀ p ∈ positives, response p = true := by decide
private theorem miss : ∀ n ∈ pivots, response n = false := by decide

private theorem witness_mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Research.PlaneGrant1584Rank72ExactOr.Core
open PEqualNP.Research.PlaneGrant1584Rank72ExactOr.Core in
theorem PEqualNP.Research.PlaneGrant1584Rank72ExactOr :
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
  (∀ p ∈ positives, C.eval ((List.range 45).map (fun j => p.testBit j)) = true) →
  (∀ n ∈ pivots, C.eval ((List.range 45).map (fun j => n.testBit j)) = false) →
  17 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length) ∧
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
  (∀ p ∈ positives, C.eval ((List.range 45).map (fun j => p.testBit j)) = true) ∧
  (∀ n ∈ pivots, C.eval ((List.range 45).map (fun j => n.testBit j)) = false) ∧
  (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length = 17 ∧ C.size = 20) := by
  refine ⟨lower,witness,witness_mono,?_,?_,?_,?_⟩
  · exact fun p hp => (response_eq p).trans (hit p hp)
  · exact fun n hn => (response_eq n).trans (miss n hn)
  · decide
  · rfl
