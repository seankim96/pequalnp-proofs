import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! A finite packing certificate for a lower bound on OR gates in a monotone circuit. -/
namespace PEqualNP.Research.PlaneGrant1887EnvelopeBoundPacking.Core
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

end PEqualNP.Research.PlaneGrant1887EnvelopeBoundPacking.Core
open PEqualNP.Research.PlaneGrant1887EnvelopeBoundPacking.Core in
theorem PEqualNP.Research.PlaneGrant1887EnvelopeBoundPacking : ∀ (width k : Nat) (positives pivots : List Nat),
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

namespace PEqualNP.Research.PlaneGrant1887EnvelopeBound.Core

open PEqualNP.CircuitLowerBounds

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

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

private theorem lastInput (C : Circuit) (m : PEqualNP.MetaComplexity.Monotone2 C)
    (xs : List Bool) {a b : Bool} (ab : a = true → b = true) :
    C.eval (xs ++ [a]) = true → C.eval (xs ++ [b]) = true := by
  exact (run C.gates (fun g hg => by simpa using (m g hg).1)
    (snoc (u := xs) (v := xs) ⟨rfl,fun _ => id⟩ ab)).2 C.output


private def posRows : List Nat := [17593326903297, 17593326903298, 17594467753992, 17594467754496, 26388346191874, 26392574050308, 26388279083024, 26388279084032, 17613660913668, 17592588730376, 17592186077216, 17592186079232, 17592320327688, 17592186109968, 17596481077312, 17592186114048, 20410288701441, 29137058267152, 20340965244960, 24739011756160, 17592253415426, 17592186306592, 17596481273920, 17592186306816, 20345260605444, 20345260605504, 24739012149376, 20341099856384, 20890856194056, 25288768487552, 20890721976576, 20890721977344, 17592188141584, 17592188141824, 17592322359808, 17592188143616, 17592190238752, 17592324456960, 17592190239744, 17592190242816, 17729700495361, 17596489400384, 17592194434048, 17592194435072, 20899394748418, 25288784216192, 20890737707008, 20890737709056, 17867164614657, 17630874304516, 17592219599104, 17592219602944]
private def negRows : List Nat := [21445511154182]
private theorem fixed (C : PEqualNP.CircuitLowerBounds.Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ posRows, C.eval ((List.range 45).map (fun j => p.testBit j)) = true)
    (hn : ∀ n ∈ negRows, C.eval ((List.range 45).map (fun j => n.testBit j)) = false) :
    18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  apply PEqualNP.Research.PlaneGrant1887EnvelopeBoundPacking 45 18 posRows negRows (by decide) _ _ C mono hp hn
  · intro n hm
    simp only [negRows,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl
    · exact ⟨[17630874304516, 20890737707008, 17592194435072, 17592324456960, 17592188143616, 20890721977344, 20890721976576, 20341099856384, 17592253415426, 25288768487552, 20340965244960, 20410288701441, 17592186114048, 17596481077312, 17592186109968, 20890856194056, 17592186079232, 26392574050308], by decide, by decide⟩
  · exact ⟨[17630874304516, 20890737707008, 17592194435072, 17592324456960, 17592188143616, 20890721977344, 20890721976576, 20341099856384, 17592253415426, 25288768487552, 20340965244960, 20410288701441, 17592186114048, 17596481077312, 17592186109968, 20890856194056, 17592186079232, 26392574050308, 17594467754496], by decide, by decide⟩

private def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [45, 4]⟩, ⟨.or, [46, 5]⟩, ⟨.or, [47, 6]⟩, ⟨.or, [48, 7]⟩, ⟨.or, [49, 8]⟩, ⟨.or, [50, 10]⟩, ⟨.or, [51, 12]⟩, ⟨.or, [52, 13]⟩, ⟨.or, [53, 14]⟩, ⟨.or, [54, 15]⟩, ⟨.or, [55, 18]⟩, ⟨.or, [56, 19]⟩, ⟨.or, [57, 21]⟩, ⟨.or, [58, 22]⟩, ⟨.or, [59, 23]⟩, ⟨.or, [60, 24]⟩, ⟨.or, [61, 25]⟩], 62⟩
private theorem p0 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17593326903297 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p1 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17593326903298 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p2 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17594467753992 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p3 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17594467754496 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p4 (v : Bool) : witness.eval (((List.range 44).map (fun i => (26388346191874 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p5 (v : Bool) : witness.eval (((List.range 44).map (fun i => (26392574050308 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p6 (v : Bool) : witness.eval (((List.range 44).map (fun i => (26388279083024 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p7 (v : Bool) : witness.eval (((List.range 44).map (fun i => (26388279084032 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p8 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17613660913668 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p9 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592588730376 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p10 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592186077216 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p11 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592186079232 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p12 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592320327688 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p13 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592186109968 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p14 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17596481077312 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p15 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592186114048 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p16 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20410288701441 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p17 (v : Bool) : witness.eval (((List.range 44).map (fun i => (29137058267152 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p18 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20340965244960 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p19 (v : Bool) : witness.eval (((List.range 44).map (fun i => (24739011756160 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p20 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592253415426 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p21 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592186306592 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p22 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17596481273920 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p23 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592186306816 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p24 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20345260605444 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p25 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20345260605504 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p26 (v : Bool) : witness.eval (((List.range 44).map (fun i => (24739012149376 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p27 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20341099856384 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p28 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20890856194056 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p29 (v : Bool) : witness.eval (((List.range 44).map (fun i => (25288768487552 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p30 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20890721976576 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p31 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20890721977344 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p32 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592188141584 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p33 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592188141824 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p34 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592322359808 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p35 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592188143616 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p36 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592190238752 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p37 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592324456960 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p38 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592190239744 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p39 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592190242816 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p40 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17729700495361 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p41 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17596489400384 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p42 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592194434048 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p43 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592194435072 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p44 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20899394748418 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p45 (v : Bool) : witness.eval (((List.range 44).map (fun i => (25288784216192 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p46 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20890737707008 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p47 (v : Bool) : witness.eval (((List.range 44).map (fun i => (20890737709056 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p48 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17867164614657 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p49 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17630874304516 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p50 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592219599104 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem p51 (v : Bool) : witness.eval (((List.range 44).map (fun i => (17592219602944 : Nat).testBit i)) ++ [v]) = true := by cases v <;> decide
private theorem n0 (v : Bool) : witness.eval (((List.range 44).map (fun i => (21445511154182 : Nat).testBit i)) ++ [v]) = false := by cases v <;> decide
end PEqualNP.Research.PlaneGrant1887EnvelopeBound.Core
open PEqualNP.Research.PlaneGrant1887EnvelopeBound.Core in
theorem PEqualNP.Research.PlaneGrant1887EnvelopeBound : let ps : List Nat := [17593326903297, 17593326903298, 17594467753992, 17594467754496, 26388346191874, 26392574050308, 26388279083024, 26388279084032, 17613660913668, 17592588730376, 17592186077216, 17592186079232, 17592320327688, 17592186109968, 17596481077312, 17592186114048, 20410288701441, 29137058267152, 20340965244960, 24739011756160, 17592253415426, 17592186306592, 17596481273920, 17592186306816, 20345260605444, 20345260605504, 24739012149376, 20341099856384, 20890856194056, 25288768487552, 20890721976576, 20890721977344, 17592188141584, 17592188141824, 17592322359808, 17592188143616, 17592190238752, 17592324456960, 17592190239744, 17592190242816, 17729700495361, 17596489400384, 17592194434048, 17592194435072, 20899394748418, 25288784216192, 20890737707008, 20890737709056, 17867164614657, 17630874304516, 17592219599104, 17592219602944]
  let ns : List Nat := [21445511154182]
  (∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.gates.length = 18 ∧
    (∀ p ∈ ps, ∀ v : Bool, D.eval (((List.range 44).map p.testBit) ++ [v]) = true) ∧
    (∀ n ∈ ns, ∀ v : Bool, D.eval (((List.range 44).map n.testBit) ++ [v]) = false)) ∧
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
  (∀ p ∈ ps, ∃ v : Bool, (v = true → p.testBit 44 = true) ∧
    C.eval (((List.range 44).map p.testBit) ++ [v]) = true) →
  (∀ n ∈ ns, ∃ v : Bool, (n.testBit 44 = true → v = true) ∧
    C.eval (((List.range 44).map n.testBit) ++ [v]) = false) →
  18 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
    (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  intro ps ns
  constructor
  · refine ⟨witness, ?_, rfl, ?_, ?_⟩
    · unfold PEqualNP.MetaComplexity.Monotone2
      simp [witness, List.forall_mem_cons]
    · simp only [ps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51⟩
    · simp only [ns, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact n0
  · intro C hm hp hn
    apply fixed C hm
    · intro p mem
      obtain ⟨v, inc, hit⟩ := hp p mem
      simpa only [List.range_succ (n := 44), List.map_append, List.map_cons, List.map_nil] using
        lastInput C hm _ inc hit
    · intro n mem
      obtain ⟨v, inc, miss⟩ := hn n mem
      apply Bool.eq_false_iff.mpr
      intro hit
      have yes := lastInput C hm ((List.range 44).map n.testBit) inc (by
        simpa only [List.range_succ (n := 44), List.map_append, List.map_cons, List.map_nil] using hit)
      simp [miss] at yes
