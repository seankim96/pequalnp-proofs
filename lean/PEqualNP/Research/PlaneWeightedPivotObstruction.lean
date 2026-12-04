import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Rows with the same OR signature have packing capacity at most one plus its false bits. -/
namespace PEqualNP.Research.PlaneWeightedPivotObstruction.Core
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

end PEqualNP.Research.PlaneWeightedPivotObstruction.Core
open PEqualNP.Research.PlaneWeightedPivotObstruction.Core in
private theorem signatureCapacity : ∀ (width : Nat) (positives pivots : List Nat),
  let packed := fun (ns : List Nat) (m : Nat) => ∃ ps : List Nat,
    (∀ i : Fin m, ps.getD i.val 0 ∈ positives) ∧
    (∀ i j : Fin m, i ≠ j → ns.any (fun n =>
      let common := ps.getD i.val 0 &&& ps.getD j.val 0
      decide (common &&& n = common)) = true)
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
  (∀ p ∈ positives, C.eval ((List.range width).map (fun j => p.testBit j)) = true) →
  (∀ n ∈ pivots, C.eval ((List.range width).map (fun j => n.testBit j)) = false) →
  ∃ signature : Nat → List Bool,
    (∀ n, (signature n).length = (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length) ∧
    ∀ (ns : List Nat) (pivot m : Nat), (∀ n ∈ ns, n ∈ pivots) →
      (∀ n ∈ ns, signature n = signature pivot) →
      packed ns m → m ≤ 1 + (signature pivot).count false := by
  intro width positives pivots
  dsimp only
  intro C mono hp hn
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
  have eqOp : isOr = (fun g : PEqualNP.CircuitLowerBounds.Gate =>
      PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op) := by
    funext g
    cases g with
    | mk op args => cases op <;> rfl
  refine ⟨fun n => os.map (fun w => w n), ?_, ?_⟩
  · intro n
    simpa [eqOp] using hl
  · intro ns pivot m sub agree packing
    obtain ⟨ps,inc,obs⟩ := packing
    have bound := req ns ps m pivot sub inc obs (fun w hw' n hn' =>
      List.map_inj_left.mp (agree n hn') w hw')
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    simpa [Function.comp_def] using bound

namespace PEqualNP.Research.PlaneWeightedPivotObstruction.Core
private theorem allOff (xs : List Bool) (h : xs.length ≤ xs.count false) :
    xs = List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | true =>
      have := List.count_le_length (a := false) (l := xs)
      simp at h
      omega
    | false =>
      simp at h
      simpa [List.replicate_succ] using congrArg (false :: ·) (ih h)


private theorem signature_eq {xs ys : List Bool} (len : xs.length = ys.length)
    (hx : xs.length ≤ xs.count false + 1) (hy : ys.length ≤ ys.count false + 1)
    (idx : xs.idxOf true = ys.idxOf true) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      cases x <;> cases y
      · congr 1
        apply ih len <;> simp_all
      · simp at idx
      · simp at idx
      · have ax : xs.length ≤ xs.count false := by simpa using hx
        have ay : ys.length ≤ ys.count false := by simpa using hy
        rw [allOff xs ax, allOff ys ay, len]
end PEqualNP.Research.PlaneWeightedPivotObstruction.Core
open PEqualNP.Research.PlaneWeightedPivotObstruction.Core in
/-- A near-tight monochromatic family has packing capacity k; only one
distinguished class can reach k+1. Families can contain arbitrarily many pivots. -/
private theorem classCapacity : ∀ (width k : Nat) (positives pivots : List Nat),
  let packed := fun (ns : List Nat) (m : Nat) => ∃ ps : List Nat,
    (∀ i : Fin m, ps.getD i.val 0 ∈ positives) ∧
    (∀ i j : Fin m, i ≠ j → ns.any (fun n =>
      let common := ps.getD i.val 0 &&& ps.getD j.val 0
      decide (common &&& n = common)) = true)
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ p ∈ positives, C.eval ((List.range width).map (fun j => p.testBit j)) = true) →
    (∀ n ∈ pivots, C.eval ((List.range width).map (fun j => n.testBit j)) = false) →
    (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length ≤ k →
    (∀ n ∈ pivots, packed [n] k) →
    ∃ (color : Nat → Fin (k + 1)) (neutral : Fin (k + 1)),
      ∀ (ns : List Nat) (a m : Nat), a ∈ pivots → (∀ n ∈ ns, n ∈ pivots) →
        (∀ n ∈ ns, color n = color a) → packed ns m →
        m ≤ if color a = neutral then k + 1 else k := by
  intro width k positives pivots
  dsimp only
  intro C hm hp hn budget single
  obtain ⟨sig,len,bound⟩ := signatureCapacity width positives pivots C hm hp hn
  have one (n : Nat) (h : n ∈ pivots) : (sig n).length ≤ (sig n).count false + 1 := by
    have := bound [n] n k (by simpa using h) (by simp) (single n h)
    rw [len]
    omega
  let color (n : Nat) : Fin (k+1) := ⟨(sig n).idxOf true, by
    have := List.idxOf_le_length (a := true) (l := sig n)
    have := len n
    omega⟩
  let neutral : Fin (k+1) := ⟨(sig 0).length, by rw [len]; omega⟩
  refine ⟨color, neutral, ?_⟩
  intro ns a m ha sub same pack
  have agree (n : Nat) (hn' : n ∈ ns) : sig n = sig a := by
    apply signature_eq ((len n).trans (len a).symm) (one n (sub n hn')) (one a ha)
    exact congrArg Fin.val (same n hn')
  have capacity := bound ns a m sub agree pack
  have cnt := List.count_le_length (a := false) (l := sig a)
  have lengthEq := len a
  split
  · omega
  · rename_i ordinary
    by_contra! h
    have allFalse := allOff (sig a) (by omega)
    apply ordinary
    apply Fin.ext
    change (sig a).idxOf true = (sig 0).length
    conv_lhs => rw [allFalse]
    simp [len]

namespace PEqualNP.Research.PlaneWeightedPivotObstruction.Core
private theorem colorMass {k : Nat} (color : Nat → Fin (k+1)) (weight : Nat → Nat)
    (ps : List Nat) :
    (ps.map weight).sum = ∑ c : Fin (k+1), ((ps.filter (fun n => color n == c)).map weight).sum := by
  induction ps with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
    calc
      _ = ∑ c : Fin (k+1), ((if color n = c then weight n else 0) +
          ((ns.filter (fun x => color x == c)).map weight).sum) := by
            rw [Finset.sum_add_distrib]
            simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : color n = c <;> simp [h]

end PEqualNP.Research.PlaneWeightedPivotObstruction.Core
open PEqualNP.Research.PlaneWeightedPivotObstruction.Core in
theorem PEqualNP.Research.PlaneWeightedPivotObstruction : ∀ (width k : Nat) (positives pivots : List Nat),
  let packed := fun (ns : List Nat) (m : Nat) => ∃ ps : List Nat,
    (∀ i : Fin m, ps.getD i.val 0 ∈ positives) ∧
    (∀ i j : Fin m, i ≠ j → ns.any (fun n =>
      let common := ps.getD i.val 0 &&& ps.getD j.val 0
      decide (common &&& n = common)) = true)
  ∀ (weight : Nat → Nat) (ordinary exceptional : Nat) (anchors : List Nat),
    (∀ n ∈ anchors, n ∈ pivots ∧ packed [n] (k+1)) →
    (∀ n ∈ pivots, packed [n] k) →
    (∀ ns : List Nat, ns.Sublist pivots → ordinary < (ns.map weight).sum → packed ns (k+1)) →
    (∀ ns : List Nat, ns.Sublist pivots → (∀ n ∈ anchors, n ∈ ns) → exceptional < (ns.map weight).sum → packed ns (k+2)) →
    k * ordinary + exceptional < (pivots.map weight).sum →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ p ∈ positives, C.eval ((List.range width).map (fun j => p.testBit j)) = true) →
    (∀ n ∈ pivots, C.eval ((List.range width).map (fun j => n.testBit j)) = false) →
    k < (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  intro width k positives pivots
  dsimp only
  intro weight ordinary exceptional anchors anchorHyp singles small large overload C mono hp hn
  by_contra! budget
  obtain ⟨color,neutral,cap⟩ := classCapacity width k positives pivots C mono hp hn budget singles
  let bucket (c : Fin (k+1)) := pivots.filter (fun n => color n == c)
  have fixed (n : Nat) (h : n ∈ anchors) : color n = neutral := by
    obtain ⟨inside, pack⟩ := anchorHyp n h
    have t := cap [n] n (k+1) inside (by simpa using inside) (by simp) pack
    by_contra ne
    simp [ne] at t
  have each (c : Fin (k+1)) :
      (((bucket c).map weight).sum) ≤ if c = neutral then exceptional else ordinary := by
    by_cases empty : bucket c = []
    · simp [empty]
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ empty
    have info (n : Nat) (h : n ∈ bucket c) : n ∈ pivots ∧ color n = c := by
      simpa [bucket] using h
    have ha' := info a ha
    have bound (m : Nat) := cap (bucket c) a m ha'.1 (fun n h => (info n h).1)
      (fun n h => (info n h).2.trans ha'.2.symm)
    have sub : (bucket c).Sublist pivots := List.filter_sublist
    split <;> rename_i h
    · by_contra! bad
      have con := bound _ (large _ sub (fun n hn => by
        have mem := (anchorHyp n hn).1
        simp [bucket, mem, fixed n hn,h]) bad)
      simp [ha'.2,h] at con
    · by_contra! bad
      have con := bound _ (small _ sub bad)
      simp [ha'.2,h] at con
  have all := Finset.sum_le_sum (s := Finset.univ) (fun c _ => each c)
  have total := colorMass color weight pivots
  change (pivots.map weight).sum = ∑ c, ((bucket c).map weight).sum at total
  rw [← total] at all
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ neutral)] at all
  have rest : (∑ i ∈ (Finset.univ.erase neutral), if i = neutral then exceptional else ordinary) =
      k * ordinary := by
    calc
      _ = ∑ _i ∈ (Finset.univ.erase neutral), ordinary := Finset.sum_congr rfl (by
        intro i hi
        simp [(Finset.mem_erase.mp hi).1])
      _ = _ := by simp [Finset.card_erase_of_mem]
  rw [rest] at all
  exact (Nat.not_lt_of_ge (by simpa using all)) overload
