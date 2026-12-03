import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! A finite packing certificate for a lower bound on OR gates in a monotone circuit. -/
namespace PEqualNP.Research.PlaneGrant1871ProjectedOptimumPacking.Core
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

end PEqualNP.Research.PlaneGrant1871ProjectedOptimumPacking.Core
open PEqualNP.Research.PlaneGrant1871ProjectedOptimumPacking.Core in
theorem PEqualNP.Research.PlaneGrant1871ProjectedOptimumPacking : ∀ (width k : Nat) (positives pivots : List Nat),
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

namespace PEqualNP.Research.PlaneGrant1871ProjectedOptimum.Core
private def pivot : Nat := 12666866405954
private def positives : List Nat := [1140858881, 1140858882, 2281709576, 2281710080, 67125250, 4294983684, 16400, 17408, 8817567891460, 8796495708168, 8796093055008, 8796093057024, 134283272, 65552, 4295032896, 69632, 2818102657025, 2748779200528, 2748779200544, 7146825711744, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 7146826104960, 2748913811968, 3298670149640, 7696582443136, 3298535932160, 3298535932928, 8796095119376, 8796095119616, 8796229337600, 8796095121408, 4194336, 138412544, 4195328, 4198400, 137514450945, 4303355968, 8389632, 8390656, 3307208704002, 7696598171776, 3298551662592, 3298551664640, 274978570241, 38688260100, 33554688, 33558528]
private def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.and, [21, 27]⟩,
  ⟨.and, [10, 40]⟩,
  ⟨.and, [11, 43]⟩,
  ⟨.and, [12, 25]⟩,
  ⟨.or, [13, 14]⟩,
  ⟨.or, [48, 16]⟩,
  ⟨.or, [49, 18]⟩,
  ⟨.or, [50, 19]⟩,
  ⟨.or, [51, 3]⟩,
  ⟨.or, [52, 4]⟩,
  ⟨.or, [53, 44]⟩,
  ⟨.or, [54, 5]⟩,
  ⟨.or, [55, 22]⟩,
  ⟨.or, [56, 45]⟩,
  ⟨.or, [57, 23]⟩,
  ⟨.or, [58, 42]⟩,
  ⟨.or, [59, 46]⟩,
  ⟨.or, [60, 24]⟩,
  ⟨.or, [61, 0]⟩,
  ⟨.or, [62, 2]⟩,
  ⟨.or, [63, 8]⟩,
  ⟨.or, [64, 47]⟩], 65⟩

private def ns : List Nat := [12666866405954]
private theorem lower (C : PEqualNP.CircuitLowerBounds.Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ positives, C.eval ((List.range 44).map (fun j => p.testBit j)) = true)
    (hn : ∀ n ∈ ns, C.eval ((List.range 44).map (fun j => n.testBit j)) = false) :
    18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  apply PEqualNP.Research.PlaneGrant1871ProjectedOptimumPacking 44 18 positives ns (by decide) _ _ C mono hp hn
  · intro n hm
    simp only [ns,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl
    · exact ⟨[33558528, 3298551664640, 4303355968, 4198400, 8796229337600, 3298535932928, 3298535932160, 2748913811968, 4295229504, 7696582443136, 2748779200528, 2818102657025, 69632, 8796093057024, 2748779200544, 3298670149640, 8817567891460, 67125250], by decide, by decide⟩
  · exact ⟨[33558528, 3298551664640, 4303355968, 4198400, 8796229337600, 3298535932928, 3298535932160, 2748913811968, 4295229504, 7696582443136, 2748779200528, 2818102657025, 69632, 8796093057024, 2748779200544, 3298670149640, 8817567891460, 67125250, 2281710080], by decide, by decide⟩

private theorem pos0 : witness.eval ((List.range 44).map (fun i => (1140858881 : Nat).testBit i)) = true := by decide
private theorem pos1 : witness.eval ((List.range 44).map (fun i => (1140858882 : Nat).testBit i)) = true := by decide
private theorem pos2 : witness.eval ((List.range 44).map (fun i => (2281709576 : Nat).testBit i)) = true := by decide
private theorem pos3 : witness.eval ((List.range 44).map (fun i => (2281710080 : Nat).testBit i)) = true := by decide
private theorem pos4 : witness.eval ((List.range 44).map (fun i => (67125250 : Nat).testBit i)) = true := by decide
private theorem pos5 : witness.eval ((List.range 44).map (fun i => (4294983684 : Nat).testBit i)) = true := by decide
private theorem pos6 : witness.eval ((List.range 44).map (fun i => (16400 : Nat).testBit i)) = true := by decide
private theorem pos7 : witness.eval ((List.range 44).map (fun i => (17408 : Nat).testBit i)) = true := by decide
private theorem pos8 : witness.eval ((List.range 44).map (fun i => (8817567891460 : Nat).testBit i)) = true := by decide
private theorem pos9 : witness.eval ((List.range 44).map (fun i => (8796495708168 : Nat).testBit i)) = true := by decide
private theorem pos10 : witness.eval ((List.range 44).map (fun i => (8796093055008 : Nat).testBit i)) = true := by decide
private theorem pos11 : witness.eval ((List.range 44).map (fun i => (8796093057024 : Nat).testBit i)) = true := by decide
private theorem pos12 : witness.eval ((List.range 44).map (fun i => (134283272 : Nat).testBit i)) = true := by decide
private theorem pos13 : witness.eval ((List.range 44).map (fun i => (65552 : Nat).testBit i)) = true := by decide
private theorem pos14 : witness.eval ((List.range 44).map (fun i => (4295032896 : Nat).testBit i)) = true := by decide
private theorem pos15 : witness.eval ((List.range 44).map (fun i => (69632 : Nat).testBit i)) = true := by decide
private theorem pos16 : witness.eval ((List.range 44).map (fun i => (2818102657025 : Nat).testBit i)) = true := by decide
private theorem pos17 : witness.eval ((List.range 44).map (fun i => (2748779200528 : Nat).testBit i)) = true := by decide
private theorem pos18 : witness.eval ((List.range 44).map (fun i => (2748779200544 : Nat).testBit i)) = true := by decide
private theorem pos19 : witness.eval ((List.range 44).map (fun i => (7146825711744 : Nat).testBit i)) = true := by decide
private theorem pos20 : witness.eval ((List.range 44).map (fun i => (67371010 : Nat).testBit i)) = true := by decide
private theorem pos21 : witness.eval ((List.range 44).map (fun i => (262176 : Nat).testBit i)) = true := by decide
private theorem pos22 : witness.eval ((List.range 44).map (fun i => (4295229504 : Nat).testBit i)) = true := by decide
private theorem pos23 : witness.eval ((List.range 44).map (fun i => (262400 : Nat).testBit i)) = true := by decide
private theorem pos24 : witness.eval ((List.range 44).map (fun i => (2753074561028 : Nat).testBit i)) = true := by decide
private theorem pos25 : witness.eval ((List.range 44).map (fun i => (2753074561088 : Nat).testBit i)) = true := by decide
private theorem pos26 : witness.eval ((List.range 44).map (fun i => (7146826104960 : Nat).testBit i)) = true := by decide
private theorem pos27 : witness.eval ((List.range 44).map (fun i => (2748913811968 : Nat).testBit i)) = true := by decide
private theorem pos28 : witness.eval ((List.range 44).map (fun i => (3298670149640 : Nat).testBit i)) = true := by decide
private theorem pos29 : witness.eval ((List.range 44).map (fun i => (7696582443136 : Nat).testBit i)) = true := by decide
private theorem pos30 : witness.eval ((List.range 44).map (fun i => (3298535932160 : Nat).testBit i)) = true := by decide
private theorem pos31 : witness.eval ((List.range 44).map (fun i => (3298535932928 : Nat).testBit i)) = true := by decide
private theorem pos32 : witness.eval ((List.range 44).map (fun i => (8796095119376 : Nat).testBit i)) = true := by decide
private theorem pos33 : witness.eval ((List.range 44).map (fun i => (8796095119616 : Nat).testBit i)) = true := by decide
private theorem pos34 : witness.eval ((List.range 44).map (fun i => (8796229337600 : Nat).testBit i)) = true := by decide
private theorem pos35 : witness.eval ((List.range 44).map (fun i => (8796095121408 : Nat).testBit i)) = true := by decide
private theorem pos36 : witness.eval ((List.range 44).map (fun i => (4194336 : Nat).testBit i)) = true := by decide
private theorem pos37 : witness.eval ((List.range 44).map (fun i => (138412544 : Nat).testBit i)) = true := by decide
private theorem pos38 : witness.eval ((List.range 44).map (fun i => (4195328 : Nat).testBit i)) = true := by decide
private theorem pos39 : witness.eval ((List.range 44).map (fun i => (4198400 : Nat).testBit i)) = true := by decide
private theorem pos40 : witness.eval ((List.range 44).map (fun i => (137514450945 : Nat).testBit i)) = true := by decide
private theorem pos41 : witness.eval ((List.range 44).map (fun i => (4303355968 : Nat).testBit i)) = true := by decide
private theorem pos42 : witness.eval ((List.range 44).map (fun i => (8389632 : Nat).testBit i)) = true := by decide
private theorem pos43 : witness.eval ((List.range 44).map (fun i => (8390656 : Nat).testBit i)) = true := by decide
private theorem pos44 : witness.eval ((List.range 44).map (fun i => (3307208704002 : Nat).testBit i)) = true := by decide
private theorem pos45 : witness.eval ((List.range 44).map (fun i => (7696598171776 : Nat).testBit i)) = true := by decide
private theorem pos46 : witness.eval ((List.range 44).map (fun i => (3298551662592 : Nat).testBit i)) = true := by decide
private theorem pos47 : witness.eval ((List.range 44).map (fun i => (3298551664640 : Nat).testBit i)) = true := by decide
private theorem pos48 : witness.eval ((List.range 44).map (fun i => (274978570241 : Nat).testBit i)) = true := by decide
private theorem pos49 : witness.eval ((List.range 44).map (fun i => (38688260100 : Nat).testBit i)) = true := by decide
private theorem pos50 : witness.eval ((List.range 44).map (fun i => (33554688 : Nat).testBit i)) = true := by decide
private theorem pos51 : witness.eval ((List.range 44).map (fun i => (33558528 : Nat).testBit i)) = true := by decide
private theorem neg0 : witness.eval ((List.range 44).map (fun i => (12666866405954 : Nat).testBit i)) = false := by decide
private theorem neg1 : witness.eval ((List.range 44).map (fun i => (11566953174082 : Nat).testBit i)) = false := by decide
private theorem neg2 : witness.eval ((List.range 44).map (fun i => (12666465849410 : Nat).testBit i)) = false := by decide
private theorem neg3 : witness.eval ((List.range 44).map (fun i => (11601747019330 : Nat).testBit i)) = false := by decide
private theorem neg4 : witness.eval ((List.range 44).map (fun i => (3887718337090 : Nat).testBit i)) = false := by decide
private theorem neg5 : witness.eval ((List.range 44).map (fun i => (12701259694658 : Nat).testBit i)) = false := by decide
private theorem neg6 : witness.eval ((List.range 44).map (fun i => (8852030391490 : Nat).testBit i)) = false := by decide
private theorem neg7 : witness.eval ((List.range 44).map (fun i => (11601346462786 : Nat).testBit i)) = false := by decide

end PEqualNP.Research.PlaneGrant1871ProjectedOptimum.Core
open PEqualNP.Research.PlaneGrant1871ProjectedOptimum.Core in
theorem PEqualNP.Research.PlaneGrant1871ProjectedOptimum : let ps : List Nat := [1140858881, 1140858882, 2281709576, 2281710080, 67125250, 4294983684, 16400, 17408, 8817567891460, 8796495708168, 8796093055008, 8796093057024, 134283272, 65552, 4295032896, 69632, 2818102657025, 2748779200528, 2748779200544, 7146825711744, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 7146826104960, 2748913811968, 3298670149640, 7696582443136, 3298535932160, 3298535932928, 8796095119376, 8796095119616, 8796229337600, 8796095121408, 4194336, 138412544, 4195328, 4198400, 137514450945, 4303355968, 8389632, 8390656, 3307208704002, 7696598171776, 3298551662592, 3298551664640, 274978570241, 38688260100, 33554688, 33558528]
  let ns : List Nat := [12666866405954, 11566953174082, 12666465849410, 11601747019330, 3887718337090, 12701259694658, 8852030391490, 11601346462786]
  let evalRow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (x : Nat) =>
    C.eval ((List.range 44).map (fun j => x.testBit j))
  let separates := fun C => (∀ p ∈ ps, evalRow C p = true) ∧ (∀ n ∈ ns, evalRow C n = false)
  let cost := fun (C : PEqualNP.CircuitLowerBounds.Circuit) => (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    separates C ∧ cost C = 18 ∧ C.gates.length = 22) ∧
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    separates C → 18 ≤ cost C := by
  intro ps ns evalRow separates cost
  constructor
  · refine ⟨witness, ?_, ?_, rfl, rfl⟩
    · unfold PEqualNP.MetaComplexity.Monotone2
      simp [witness, List.forall_mem_cons]
    · constructor
      · simp only [ps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨pos0, pos1, pos2, pos3, pos4, pos5, pos6, pos7, pos8, pos9, pos10, pos11, pos12, pos13, pos14, pos15, pos16, pos17, pos18, pos19, pos20, pos21, pos22, pos23, pos24, pos25, pos26, pos27, pos28, pos29, pos30, pos31, pos32, pos33, pos34, pos35, pos36, pos37, pos38, pos39, pos40, pos41, pos42, pos43, pos44, pos45, pos46, pos47, pos48, pos49, pos50, pos51⟩
      · simp only [ns, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨neg0, neg1, neg2, neg3, neg4, neg5, neg6, neg7⟩
  · intro C hm sep
    apply lower C hm
    · intro p hp
      exact sep.1 p hp
    · intro n hn
      obtain rfl := List.mem_singleton.mp hn
      have mem : pivot ∈ ns := by decide
      exact sep.2 pivot mem
