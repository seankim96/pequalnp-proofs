import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Rows with the same OR signature have packing capacity at most one plus its false bits. -/
namespace PEqualNP.Research.PlaneCase35Rank2011PivotHits.Core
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

end PEqualNP.Research.PlaneCase35Rank2011PivotHits.Core
open PEqualNP.Research.PlaneCase35Rank2011PivotHits.Core in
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

namespace PEqualNP.Research.PlaneCase35Rank2011PivotHits.Core
private def positiveRows : List Nat := [35185512947713, 35185512947714, 35186653798408, 35186653798912, 35184439214082, 35188667072516, 35184372105232, 35184372106240, 44001939980292, 43980867797000, 52776558166048, 35184372123648, 35184506372104, 35184372154384, 35188667121728, 35184372158464, 38002474745857, 37933151289360, 55525337333792, 59923383844992, 35184439459842, 52776558395424, 35188667318336, 35184372351232, 37937446649860, 37937446649920, 59923384238208, 37933285900800, 38483042238472, 60473140576384, 38482908020992, 38482908021760, 35184374186000, 35184374186240, 35184508404224, 35184374188032, 52776562327584, 35184510501376, 35184376284160, 35184376287232, 35321886539777, 35188675444800, 35184380478464, 35184380479488, 38491580792834, 60473156305024, 38482923751424, 38482923753472, 35459350659073, 35223060348932, 35184405643520, 35184405647360]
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

private def fits (ns : List Nat) (m : Nat) :=
  ∃ ps : List Nat, (∀ i : Fin m, ps.getD i.val 0 ∈ positiveRows) ∧
    ∀ i j : Fin m, i ≠ j → ns.any (fun n =>
      let common := ps.getD i.val 0 &&& ps.getD j.val 0
      decide (common &&& n = common)) = true
private def negative (i : Fin 4) : Nat := [47851238494786, 56079598813734, 56625067475241, 56079607153249].getD i.val 0
private def flags0 : List Nat := [35184405647360, 38482923753472, 35188675444800, 35184376287232, 35184508404224, 38482908021760, 38482908020992, 37933285900800, 35188667318336, 37933151289360, 38002474745857, 35184372158464, 35184372123648, 60473140576384, 38483042238472, 44001939980292, 35184439214082, 35186653798912]
private theorem pack0 : fits [negative 0] 18 := by
  refine ⟨flags0, ?_, ?_⟩ <;> decide
private def flags1 : List Nat := [35223060348932, 38491580792834, 35184380479488, 35321886539777, 35184510501376, 35184508404224, 35184380478464, 38482908020992, 60473140576384, 52776558395424, 37933285900800, 35184372158464, 35188675444800, 35184372154384, 38483042238472, 52776558166048, 35188667072516, 35186653798912]
private theorem pack1 : fits [negative 1] 18 := by
  refine ⟨flags1, ?_, ?_⟩ <;> decide
private def flags2 : List Nat := [35184405643520, 38482923753472, 38482923751424, 35321886539777, 52776562327584, 35184374186240, 38482908020992, 37933285900800, 60473156305024, 35184372351232, 55525337333792, 35184506372104, 52776558166048, 35184372106240, 35184372105232, 37937446649920, 38491580792834, 35186653798408]
private theorem pack2 : fits [negative 2] 18 := by
  refine ⟨flags2, ?_, ?_⟩ <;> decide
private def flags3 : List Nat := [35459350659073, 38482923753472, 38482923751424, 35188675444800, 35184510501376, 35184508404224, 38482908020992, 60473156305024, 38483042238472, 35188667318336, 37933285900800, 35188667121728, 52776558166048, 38482908021760, 35184372105232, 35188667072516, 38491580792834, 35186653798912]
private theorem pack3 : fits [negative 3] 18 := by
  refine ⟨flags3, ?_, ?_⟩ <;> decide
private def flags01 : List Nat := [35184405647360, 38482923753472, 35188675444800, 35184376287232, 35184508404224, 35184380478464, 38482908020992, 60473140576384, 37933285900800, 35188667318336, 55525337333792, 35321886539777, 35184372158464, 35188667121728, 37933151289360, 35184380479488, 52776558166048, 38483042238472, 44001939980292]
private theorem pack01 : fits [negative 0,negative 1] 19 := by
  refine ⟨flags01, ?_, ?_⟩ <;> decide
private def flags02 : List Nat := [35184405647360, 38482923753472, 38491580792834, 35188675444800, 35184376287232, 35184508404224, 38482908020992, 38483042238472, 37933285900800, 60473156305024, 37937446649920, 35184372351232, 55525337333792, 38002474745857, 35184372158464, 38482923751424, 52776558166048, 43980867797000, 38482908021760]
private theorem pack02 : fits [negative 0,negative 2] 19 := by
  refine ⟨flags02, ?_, ?_⟩ <;> decide
private def flags03 : List Nat := [35184405647360, 38482923753472, 38491580792834, 35188675444800, 35184376287232, 35184508404224, 38482908020992, 60473156305024, 37933285900800, 35188667318336, 55525337333792, 38002474745857, 35184372158464, 38482923751424, 52776558166048, 38483042238472, 38482908021760, 37933151289360, 44001939980292]
private theorem pack03 : fits [negative 0,negative 3] 19 := by
  refine ⟨flags03, ?_, ?_⟩ <;> decide
private def flags12 : List Nat := [35184405643520, 38491580792834, 38482923751424, 35321886539777, 35184510501376, 35184508404224, 38482908020992, 38483042238472, 37933285900800, 60473156305024, 37937446649860, 35184372351232, 55525337333792, 38482923753472, 35188675444800, 35184506372104, 52776558166048, 35184380478464, 35184372154384]
private theorem pack12 : fits [negative 1,negative 2] 19 := by
  refine ⟨flags12, ?_, ?_⟩ <;> decide
private def flags13 : List Nat := [35223060348932, 38491580792834, 38482923751424, 35188675444800, 35321886539777, 35184510501376, 35184508404224, 38482908020992, 60473156305024, 35188667318336, 37933285900800, 38482923753472, 35188667121728, 38483042238472, 52776558166048, 35184380478464, 35184372154384, 35188667072516, 35184439214082]
private theorem pack13 : fits [negative 1,negative 3] 19 := by
  refine ⟨flags13, ?_, ?_⟩ <;> decide
private def flags23 : List Nat := [35184405643520, 38482923753472, 38482923751424, 35188675444800, 35184510501376, 35184508404224, 38482908020992, 38483042238472, 37933285900800, 60473156305024, 37937446649920, 35184372351232, 55525337333792, 35188667121728, 52776558166048, 38482908021760, 35184372105232, 35188667072516, 38491580792834]
private theorem pack23 : fits [negative 2,negative 3] 19 := by
  refine ⟨flags23, ?_, ?_⟩ <;> decide

private theorem pairLower (i j : Fin 4) (lt : i < j) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ positiveRows, C.eval ((List.range 46).map (fun a => p.testBit a)) = true)
    (hn : ∀ n ∈ [negative i,negative j], C.eval ((List.range 46).map (fun a => n.testBit a)) = false) :
    18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  have single (a : Fin 4) : fits [negative a] 18 := by
    fin_cases a <;> first | exact pack0 | exact pack1 | exact pack2 | exact pack3
  have joint : fits [negative i, negative j] 19 := by
    fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert lt; decide) | exact pack01 | exact pack02 | exact pack03 |
              exact pack12 | exact pack13 | exact pack23
  obtain ⟨sig,len,bound⟩ := signatureCapacity 46 positiveRows [negative i,negative j] C hm hp hn
  by_contra! small
  have off (a : Fin 4) (h : negative a ∈ [negative i,negative j]) :
      sig (negative a) = List.replicate (sig (negative a)).length false := by
    have := bound [negative a] (negative a) 18 (by simpa using h) (by simp) (single a)
    apply allOff
    have := len (negative a)
    omega
  have eq : sig (negative j) = sig (negative i) := by
    rw [off j (by simp), off i (by simp), len, len]
  have := bound [negative i,negative j] (negative i) 19 (fun _ => id)
    (by intro n h; simp at h; rcases h with h|h <;> subst n <;> simp [eq]) joint
  have := List.count_le_length (a := false) (l := sig (negative i))
  have := len (negative i)
  omega

open PEqualNP.CircuitLowerBounds
private def agrees (label a b : Bool) : Prop := a = label → b = label

private theorem gateAgrees (op : GateOp) (mono : op = .and ∨ op = .or)
    (is : List Nat) (x y : Nat → Bool) (label : Bool)
    (h : ∀ i, agrees label (x i) (y i)) :
    agrees label (op.eval (is.map x)) (op.eval (is.map y)) := by
  rcases mono with rfl | rfl <;> cases label <;>
    simp_all [agrees, GateOp.eval, List.all_map, List.any_map] <;> grind


private theorem monoSteps (gs : List Gate) (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (xs ys : List Bool) (len : xs.length = ys.length)
    (h : ∀ i, agrees true (xs.getD i false) (ys.getD i false)) :
    ∀ i, agrees true ((gs.foldl step xs).getD i false) ((gs.foldl step ys).getD i false) := by
  induction gs generalizing xs ys with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun e he => hm e (List.mem_cons_of_mem _ he)) (step xs g) (step ys g)
    · simp [step,len]
    · intro i
      unfold step
      by_cases low : i < xs.length
      · rw [List.getD_append _ _ _ _ low, List.getD_append _ _ _ _ (len ▸ low)]
        exact h i
      · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), ← len]
        cases i - xs.length with
        | zero => exact gateAgrees g.op (hm g (by simp)) g.inputs _ _ true h
        | succ j => simp [agrees]

private theorem raiseLast (C : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (xs : List Bool) (v : Bool) : C.eval (xs ++ [v]) = true → C.eval (xs ++ [true]) = true := by
  apply monoSteps C.gates (fun g hg => (hm g hg).1) _ _ (by simp) _ C.output
  intro i
  by_cases low : i < xs.length
  · rw [List.getD_append _ _ _ _ low, List.getD_append _ _ _ _ low]
    exact id
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega)]
    cases i - xs.length <;> simp [agrees]
end PEqualNP.Research.PlaneCase35Rank2011PivotHits.Core
open PEqualNP.Research.PlaneCase35Rank2011PivotHits.Core in
theorem PEqualNP.Research.PlaneCase35Rank2011PivotHits :
∀ (grant : Nat → Bool) (i j : Fin 4), i < j → grant (negative i) = true → grant (negative j) = true →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ p ∈ positiveRows, C.eval ((List.range 45).map p.testBit ++ [grant p]) = true) →
    (∀ n ∈ [negative i,negative j], C.eval ((List.range 45).map n.testBit ++ [grant n]) = false) →
    18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  intro grant i j lt hi hj C hm hp hn
  apply pairLower i j lt C hm
  · intro p h
    have high : ∀ v ∈ positiveRows, v.testBit 45 = true := by decide
    rw [List.range_succ,List.map_append]
    simpa [high p h] using (raiseLast C hm _ _ (hp p h))
  · intro n h
    have high : ∀ a : Fin 4, (negative a).testBit 45 = true := by decide
    have same := hn n h
    simp at h
    rcases h with h|h <;> subst n <;> rw [List.range_succ,List.map_append] <;>
      simpa [hi,hj,high] using same
