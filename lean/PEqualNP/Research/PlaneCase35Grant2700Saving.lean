import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! OR(13,42) saves exactly one residual OR on the pivot-46 projection of Case 35 at ranks (5,82). -/
namespace PEqualNP.Research.PlaneCase35Grant2700SavingPacking.Core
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

end PEqualNP.Research.PlaneCase35Grant2700SavingPacking.Core
open PEqualNP.Research.PlaneCase35Grant2700SavingPacking.Core in
theorem PEqualNP.Research.PlaneCase35Grant2700SavingPacking : ∀ (width k : Nat) (positives pivots : List Nat),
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


namespace PEqualNP.Research.PlaneCase35Grant2700SavingProof
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
namespace Old
private def ps : List Nat := [26389419925505, 8797233881090, 2281709576, 2281710080, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 17592186114048, 29206381723649, 2748779200528, 2748779200544, 7146825711744, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 7146826104960, 2748913811968, 3298670149640, 7696582443136, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 17592190242816, 17729700495361, 4303355968, 8389632, 8390656, 3307208704002, 7696598171776, 3298551662592, 20890737709056, 17867164614657, 38688260100, 33554688, 17592219602944]
private def pivot : Nat := 21462959428162
private def witness : Circuit := ⟨[
  ⟨.or, [43, 31]⟩,
  ⟨.or, [45, 14]⟩,
  ⟨.or, [46, 2]⟩,
  ⟨.or, [47, 3]⟩,
  ⟨.or, [48, 5]⟩,
  ⟨.or, [49, 11]⟩,
  ⟨.or, [50, 4]⟩,
  ⟨.or, [51, 16]⟩,
  ⟨.or, [52, 42]⟩,
  ⟨.or, [53, 18]⟩,
  ⟨.or, [54, 19]⟩,
  ⟨.or, [55, 8]⟩,
  ⟨.or, [56, 10]⟩,
  ⟨.or, [57, 21]⟩,
  ⟨.or, [58, 22]⟩,
  ⟨.or, [59, 23]⟩,
  ⟨.or, [60, 24]⟩,
  ⟨.or, [61, 25]⟩], 62⟩
private theorem h0 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 26389419925505) = true := by decide
private theorem h1 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 8797233881090) = true := by decide
private theorem h2 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 2281709576) = true := by decide
private theorem h3 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 2281710080) = true := by decide
private theorem h4 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 67125250) = true := by decide
private theorem h5 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 4294983684) = true := by decide
private theorem h6 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 16400) = true := by decide
private theorem h7 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 17408) = true := by decide
private theorem h8 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 21474869252) = true := by decide
private theorem h9 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 402685960) = true := by decide
private theorem h10 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 32800) = true := by decide
private theorem h11 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 34816) = true := by decide
private theorem h12 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 134283272) = true := by decide
private theorem h13 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 65552) = true := by decide
private theorem h14 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 4295032896) = true := by decide
private theorem h15 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 17592186114048) = true := by decide
private theorem h16 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 29206381723649) = true := by decide
private theorem h17 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 2748779200528) = true := by decide
private theorem h18 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 2748779200544) = true := by decide
private theorem h19 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 7146825711744) = true := by decide
private theorem h20 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 67371010) = true := by decide
private theorem h21 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 262176) = true := by decide
private theorem h22 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 4295229504) = true := by decide
private theorem h23 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 262400) = true := by decide
private theorem h24 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 2753074561028) = true := by decide
private theorem h25 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 2753074561088) = true := by decide
private theorem h26 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 7146826104960) = true := by decide
private theorem h27 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 2748913811968) = true := by decide
private theorem h28 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 3298670149640) = true := by decide
private theorem h29 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 7696582443136) = true := by decide
private theorem h30 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 3298535932160) = true := by decide
private theorem h31 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 3298535932928) = true := by decide
private theorem h32 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 2097168) = true := by decide
private theorem h33 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 2097408) = true := by decide
private theorem h34 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 136315392) = true := by decide
private theorem h35 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 2099200) = true := by decide
private theorem h36 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 4194336) = true := by decide
private theorem h37 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 138412544) = true := by decide
private theorem h38 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 4195328) = true := by decide
private theorem h39 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 17592190242816) = true := by decide
private theorem h40 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 17729700495361) = true := by decide
private theorem h41 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 4303355968) = true := by decide
private theorem h42 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 8389632) = true := by decide
private theorem h43 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 8390656) = true := by decide
private theorem h44 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 3307208704002) = true := by decide
private theorem h45 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 7696598171776) = true := by decide
private theorem h46 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 3298551662592) = true := by decide
private theorem h47 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 20890737709056) = true := by decide
private theorem h48 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 17867164614657) = true := by decide
private theorem h49 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 38688260100) = true := by decide
private theorem h50 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 33554688) = true := by decide
private theorem h51 : witness.eval ((fun (x : Nat) => (List.range 45).map (fun j => x.testBit j)) 17592219602944) = true := by decide
private theorem result :
  let optimum := fun (width k : Nat) (ps : List Nat) (n : Nat) =>
    let row := fun (x : Nat) => (List.range width).map (fun j => x.testBit j)
    let ok := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.Monotone2 C ∧ (∀ p ∈ ps, C.eval (row p) = true) ∧ C.eval (row n) = false
    (∃ C, ok C ∧ C.gates.length = k) ∧
      ∀ C, ok C → k ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length
  optimum 45 18 ps pivot := by
  intro optimum
  constructor
  · refine ⟨witness, ⟨?_, ?_, by decide⟩, rfl⟩
    · unfold Monotone2
      simp [witness, List.forall_mem_cons]
    · simp only [ps,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51⟩
  · rintro C ⟨hm,hp,hn⟩
    refine PEqualNP.Research.PlaneCase35Grant2700SavingPacking 45 18 ps [pivot] (by decide) ?_ ?_ C hm hp (by simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] using hn)
    · rintro n h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨[17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 7696582443136, 2748779200528, 29206381723649, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250], by decide, by decide⟩
    · exact ⟨[17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 7696582443136, 2748779200528, 29206381723649, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 2281710080], by decide, by decide⟩
end Old
namespace New
private def ps : List Nat := [61573792014337, 43981605969922, 35186653798408, 35186653798912, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 17592186114048, 29206381723649, 2748779200528, 2748779200544, 42331197800576, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 42331198193792, 2748913811968, 3298670149640, 42880954531968, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 17592190242816, 17729700495361, 4303355968, 8389632, 8390656, 3307208704002, 42880970260608, 3298551662592, 20890737709056, 17867164614657, 38688260100, 33554688, 17592219602944]
private def pivot : Nat := 21462959428162
private def witness : Circuit := ⟨[
  ⟨.or, [43, 3]⟩,
  ⟨.or, [46, 45]⟩,
  ⟨.or, [47, 14]⟩,
  ⟨.or, [48, 2]⟩,
  ⟨.or, [49, 5]⟩,
  ⟨.or, [50, 11]⟩,
  ⟨.or, [51, 16]⟩,
  ⟨.or, [52, 4]⟩,
  ⟨.or, [53, 18]⟩,
  ⟨.or, [54, 19]⟩,
  ⟨.or, [55, 8]⟩,
  ⟨.or, [56, 10]⟩,
  ⟨.or, [57, 21]⟩,
  ⟨.or, [58, 22]⟩,
  ⟨.or, [59, 23]⟩,
  ⟨.or, [60, 24]⟩,
  ⟨.or, [61, 25]⟩], 62⟩
private theorem h0 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 61573792014337) = true := by decide
private theorem h1 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 43981605969922) = true := by decide
private theorem h2 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 35186653798408) = true := by decide
private theorem h3 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 35186653798912) = true := by decide
private theorem h4 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 67125250) = true := by decide
private theorem h5 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 4294983684) = true := by decide
private theorem h6 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 16400) = true := by decide
private theorem h7 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 17408) = true := by decide
private theorem h8 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 21474869252) = true := by decide
private theorem h9 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 402685960) = true := by decide
private theorem h10 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 32800) = true := by decide
private theorem h11 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 34816) = true := by decide
private theorem h12 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 134283272) = true := by decide
private theorem h13 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 65552) = true := by decide
private theorem h14 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 4295032896) = true := by decide
private theorem h15 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 17592186114048) = true := by decide
private theorem h16 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 29206381723649) = true := by decide
private theorem h17 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 2748779200528) = true := by decide
private theorem h18 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 2748779200544) = true := by decide
private theorem h19 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 42331197800576) = true := by decide
private theorem h20 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 67371010) = true := by decide
private theorem h21 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 262176) = true := by decide
private theorem h22 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 4295229504) = true := by decide
private theorem h23 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 262400) = true := by decide
private theorem h24 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 2753074561028) = true := by decide
private theorem h25 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 2753074561088) = true := by decide
private theorem h26 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 42331198193792) = true := by decide
private theorem h27 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 2748913811968) = true := by decide
private theorem h28 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 3298670149640) = true := by decide
private theorem h29 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 42880954531968) = true := by decide
private theorem h30 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 3298535932160) = true := by decide
private theorem h31 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 3298535932928) = true := by decide
private theorem h32 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 2097168) = true := by decide
private theorem h33 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 2097408) = true := by decide
private theorem h34 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 136315392) = true := by decide
private theorem h35 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 2099200) = true := by decide
private theorem h36 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 4194336) = true := by decide
private theorem h37 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 138412544) = true := by decide
private theorem h38 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 4195328) = true := by decide
private theorem h39 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 17592190242816) = true := by decide
private theorem h40 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 17729700495361) = true := by decide
private theorem h41 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 4303355968) = true := by decide
private theorem h42 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 8389632) = true := by decide
private theorem h43 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 8390656) = true := by decide
private theorem h44 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 3307208704002) = true := by decide
private theorem h45 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 42880970260608) = true := by decide
private theorem h46 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 3298551662592) = true := by decide
private theorem h47 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 20890737709056) = true := by decide
private theorem h48 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 17867164614657) = true := by decide
private theorem h49 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 38688260100) = true := by decide
private theorem h50 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 33554688) = true := by decide
private theorem h51 : witness.eval ((fun (x : Nat) => (List.range 46).map (fun j => x.testBit j)) 17592219602944) = true := by decide
private theorem result :
  let optimum := fun (width k : Nat) (ps : List Nat) (n : Nat) =>
    let row := fun (x : Nat) => (List.range width).map (fun j => x.testBit j)
    let ok := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.Monotone2 C ∧ (∀ p ∈ ps, C.eval (row p) = true) ∧ C.eval (row n) = false
    (∃ C, ok C ∧ C.gates.length = k) ∧
      ∀ C, ok C → k ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length
  optimum 46 17 ps pivot := by
  intro optimum
  constructor
  · refine ⟨witness, ⟨?_, ?_, by decide⟩, rfl⟩
    · unfold Monotone2
      simp [witness, List.forall_mem_cons]
    · simp only [ps,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51⟩
  · rintro C ⟨hm,hp,hn⟩
    refine PEqualNP.Research.PlaneCase35Grant2700SavingPacking 46 17 ps [pivot] (by decide) ?_ ?_ C hm hp (by simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] using hn)
    · rintro n h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨[17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 29206381723649, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250], by decide, by decide⟩
    · exact ⟨[17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 29206381723649, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], by decide, by decide⟩
end New
end PEqualNP.Research.PlaneCase35Grant2700SavingProof
open PEqualNP.Research.PlaneCase35Grant2700SavingProof in
theorem PEqualNP.Research.PlaneCase35Grant2700Saving : let ps : List Nat := [26389419925505, 8797233881090, 2281709576, 2281710080, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 17592186114048, 29206381723649, 2748779200528, 2748779200544, 7146825711744, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 7146826104960, 2748913811968, 3298670149640, 7696582443136, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 17592190242816, 17729700495361, 4303355968, 8389632, 8390656, 3307208704002, 7696598171776, 3298551662592, 20890737709056, 17867164614657, 38688260100, 33554688, 17592219602944]
  let pivot : Nat := 21462959428162
  let grant := fun (x : Nat) => if x.testBit 13 || x.testBit 42 then x + 2^45 else x
  let optimum := fun (width k : Nat) (ps : List Nat) (n : Nat) =>
    let row := fun (x : Nat) => (List.range width).map (fun j => x.testBit j)
    let ok := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.Monotone2 C ∧ (∀ p ∈ ps, C.eval (row p) = true) ∧ C.eval (row n) = false
    (∃ C, ok C ∧ C.gates.length = k) ∧
      ∀ C, ok C → k ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length
  optimum 45 18 ps pivot ∧ optimum 46 17 (ps.map grant) (grant pivot) := by
  exact ⟨Old.result, New.result⟩
