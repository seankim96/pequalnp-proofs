import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Case 35 after OR ranks (14,214). Each of eleven flag packings
obstructs a monotone suffix, even after arbitrarily many supplied columns
whose common bits on any pair of flags are present at the negative pivot.
The standalone single-pivot circuit proof follows PlaneCase35R209FourthOrPacking. -/
namespace PEqualNP.Research.PlaneCase35R214PackedExtensions.Core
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

private theorem singleBound (width k : Nat) (pts : Fin k → Nat) (pivot : Nat)
    (obs : ∀ i j, i ≠ j →
      (pts i &&& pts j) &&& pivot = pts i &&& pts j)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (hp' : ∀ i, C.eval ((List.range width).map (fun j => (pts i).testBit j)) = true)
    (hn' : C.eval ((List.range width).map (fun j => pivot.testBit j)) = false) :
    k ≤ 1 + (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  let positives := List.ofFn pts
  let pivots := [pivot]
  have hp : ∀ p ∈ positives, C.eval ((List.range width).map (fun j => p.testBit j)) = true := by
    simp only [positives, List.mem_ofFn, forall_exists_index]
    rintro p i rfl
    exact hp' i
  have hn : ∀ n ∈ pivots, C.eval ((List.range width).map (fun j => n.testBit j)) = false := by
    simpa [pivots] using hn'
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
  have atIndex (i : Fin k) : positives.getD i.val 0 = pts i := by
    simp [positives,List.getD_eq_getElem?_getD, i.isLt]
  have h := req pivots positives k pivot (fun _ h => h)
    (fun i => by rw [atIndex]; exact List.mem_ofFn.mpr ⟨i,rfl⟩)
    (fun i j neq => by
      change decide (((positives.getD i.val 0 &&& positives.getD j.val 0) &&& pivot) = _) || false = true
      rw [atIndex i,atIndex j,obs i j neq]
      simp)
    (by simp [pivots])
  have total := List.length_filter_le (fun w : Col => !(w pivot)) os
  have eqOp : isOr = (fun g : PEqualNP.CircuitLowerBounds.Gate =>
      PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op) := by
    funext g
    cases g with
    | mk op args => cases op <;> rfl
  rw [eqOp] at hl
  simp at hl
  omega

end PEqualNP.Research.PlaneCase35R214PackedExtensions.Core

open PEqualNP.Research.PlaneCase35R214PackedExtensions.Core in
theorem PEqualNP.Research.PlaneCase35R214PackedExtensions :
  let packs : List (List Nat × Nat) := [([38688260100, 20890737707008, 17592194435072, 138412544, 17592188143616, 3298535932928, 3298535932160, 2748913811968, 67371010, 7696582443136, 2748779200544, 29206381723649, 69632, 4295032896, 2748779200528, 3298670149640, 17592186079232, 4294983684, 2281710080], 21445511154182),
    ([38688260100, 20890737707008, 17592194435072, 138412544, 17592188143616, 3298535932928, 3298535932160, 2748913811968, 67371010, 7696582443136, 2748779200544, 29206381723649, 69632, 4295032896, 2748779200528, 3298670149640, 17592186079232, 4294983684, 1140858882], 21445511154182),
    ([38688260100, 20890737707008, 17592194435072, 138412544, 17592188143616, 3298535932928, 3298535932160, 2748913811968, 67371010, 7696582443136, 2748779200544, 29206381723649, 69632, 4295032896, 2748779200528, 3298670149640, 17592186079232, 67125250, 2281710080], 21445511154182),
    ([38688260100, 20890737707008, 17592194435072, 138412544, 17592188143616, 3298535932928, 3298535932160, 2748913811968, 67371010, 7696582443136, 2748779200544, 29206381723649, 69632, 4295032896, 2748779200528, 3298670149640, 21474869252, 4294983684, 2281710080], 21445511154182),
    ([33558528, 38688260100, 20890737707008, 17592194435072, 138412544, 17592188143616, 3298535932928, 33554688, 3298670149640, 2748913811968, 4295229504, 7696582443136, 2748779200544, 2748779200528, 17867164614657, 4295032896, 17592186079232, 67125250, 2281710080], 21479904381506),
    ([38688260100, 20890737707008, 17592194435072, 138412544, 17592188143616, 3298535932928, 3298535932160, 2748913811968, 67371010, 7696582443136, 2748779200544, 29206381723649, 69632, 4295032896, 65552, 3298670149640, 17592186079232, 4294983684, 2281710080], 21445511154182),
    ([38688260100, 20890737707008, 17592194435072, 138412544, 17592188143616, 3298535932928, 3298535932160, 2753074561028, 67371010, 7696582443136, 2748779200544, 29206381723649, 69632, 4295032896, 2748779200528, 3298670149640, 17592186079232, 4294983684, 2281710080], 21445511154182),
    ([38688260100, 20890737707008, 17592194435072, 138412544, 17592188143616, 3298535932928, 3298535932160, 2748913811968, 67371010, 7696582443136, 2748779200544, 29206381723649, 69632, 4295032896, 2748779200528, 134283272, 17592186079232, 4294983684, 2281710080], 21445511154182),
    ([38688260100, 20890737707008, 17592194435072, 138412544, 17592188143616, 3298535932928, 3298535932160, 2748913811968, 67371010, 7146825711744, 2748779200544, 29206381723649, 69632, 4295032896, 2748779200528, 3298670149640, 17592186079232, 4294983684, 2281710080], 21445511154182),
    ([38688260100, 20890737707008, 17592194435072, 138412544, 136315392, 3298535932928, 3298535932160, 2748913811968, 67371010, 7696582443136, 2748779200544, 29206381723649, 69632, 4295032896, 2748779200528, 3298670149640, 17592186079232, 4294983684, 2281710080], 21445511154182),
    ([33558528, 38688260100, 20890737707008, 4303355968, 138412544, 17592188143616, 3298535932928, 33554688, 3298670149640, 2748913811968, 4295229504, 7696582443136, 2748779200544, 2748779200528, 17867164614657, 4295032896, 17592186079232, 67125250, 2281710080], 21479904381506)]
  ∀ (s : Fin 11) (extra : Nat) (signals : Fin 19 → Nat) (negative : Nat),
    let rows := (packs.getD s.val ([],0)).1
    let pivot := (packs.getD s.val ([],0)).2
    let wire := fun (lo hi : Nat) => 2^45 * hi + lo
    (∀ i j, i ≠ j → (signals i &&& signals j) &&& negative = signals i &&& signals j) →
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ i : Fin 19, C.eval ((List.range (45 + extra)).map (fun k =>
      (wire (rows.getD i.val 0) (signals i)).testBit k)) = true) →
    C.eval ((List.range (45 + extra)).map (fun k => (wire pivot negative).testBit k)) = false →
    18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  intro packs s extra signals negative rows pivot wire keep C mono hp hn
  have lows : ∀ s : Fin 11, ∀ i : Fin 19,
      ((packs.getD s.val ([],0)).1.getD i.val 0) < 2^45 := by decide
  have negs : ∀ s : Fin 11, (packs.getD s.val ([],0)).2 < 2^45 := by decide
  have pairs : ∀ s : Fin 11, ∀ i j : Fin 19, i ≠ j →
      let entry := packs.getD s.val ([],0)
      let c := entry.1.getD i.val 0 &&& entry.1.getD j.val 0
      c &&& entry.2 = c := by decide
  let pts := fun i : Fin 19 => wire (rows.getD i.val 0) (signals i)
  have obs (i j : Fin 19) (ne : i ≠ j) :
      (pts i &&& pts j) &&& wire pivot negative = pts i &&& pts j := by
    apply Nat.eq_of_testBit_eq
    intro k
    have low := congrArg (fun n : Nat => n.testBit k) (pairs s i j ne)
    have high := congrArg (fun n : Nat => n.testBit (k-45)) (keep i j ne)
    simp only [Nat.testBit_and] at low high
    have split (a : Fin 19) : (pts a).testBit k = if k < 45 then
        (rows.getD a.val 0).testBit k else (signals a).testBit (k-45) :=
      Nat.testBit_two_pow_mul_add (signals a) (lows s a) k
    have splitNeg : (wire pivot negative).testBit k = if k < 45 then
        pivot.testBit k else negative.testBit (k-45) :=
      Nat.testBit_two_pow_mul_add negative (negs s) k
    simp only [Nat.testBit_and,split,splitNeg]
    by_cases h : k < 45
    · simpa only [if_pos h] using low
    · simpa only [if_neg h] using high
  have bound := singleBound (45 + extra) 19 pts (wire pivot negative) obs C mono hp hn
  omega
