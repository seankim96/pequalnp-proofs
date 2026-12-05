import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Case 35, OR ranks (6,180,2642). Each operand of the fourth OR must cover exactly one packed positive at each pivot, and the two hits must differ. -/
namespace PEqualNP.Research.PlaneCase35FourthOperandMatchingProof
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

private theorem pivotCapacity (width : Nat) (positive : Fin 18 → Nat) (pivot : Nat)
    (C : Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ i, C.eval ((List.range width).map (fun j => (positive i).testBit j)) = true)
    (hn : C.eval ((List.range width).map (fun j => pivot.testBit j)) = false)
    (obs : ∀ i j, i ≠ j → (positive i &&& positive j) &&& pivot = positive i &&& positive j) :
    17 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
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
  let rows := List.ofFn positive
  have read (i : Fin 18) : rows.getD i.val 0 = positive i := by
    fin_cases i <;> rfl
  have pos : ∀ p ∈ rows, meet (vs.getD C.output [zero]) p = true := by
    intro p h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (eqv _).symm.trans (hp i)
  have neg : ∀ n ∈ [pivot], meet (vs.getD C.output [zero]) n = false := by
    intro n h
    obtain rfl := List.mem_singleton.mp h
    exact (eqv _).symm.trans hn
  have req := required ht (readLegal hz hw C.output) pos neg [pivot] rows 18 pivot (fun _ h => h)
    (fun i => by rw [read]; exact List.mem_ofFn.mpr ⟨i,rfl⟩)
    (fun i j hij => by
      change (decide (_ = _) || false) = true
      rw [read i, read j, obs i j hij]
      simp) (by simp)
  have le := List.length_filter_le (fun w : Col => !(w pivot)) os
  have bound : 17 ≤ os.length := by omega
  rw [hl] at bound
  have eqOp : isOr = (fun g : PEqualNP.CircuitLowerBounds.Gate =>
      PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op) := by
    funext g
    cases g with
    | mk op args => cases op <;> rfl
  rw [eqOp] at bound
  simpa only [List.length_nil,Nat.zero_add] using bound

private theorem packInter {n : Nat} (xs : List Nat) (pivot : Nat) (size : xs.length = n)
    (hp : xs.Pairwise (fun x y => (x &&& y) &&& pivot = x &&& y))
    (i j : Fin n) (hne : i ≠ j) :
    (xs.getD i.val 0 &&& xs.getD j.val 0) &&& pivot = xs.getD i.val 0 &&& xs.getD j.val 0 := by
  have hi : i.val < xs.length := size ▸ i.isLt
  have hj : j.val < xs.length := size ▸ j.isLt
  rw [← List.getElem_eq_getD (h := hi), ← List.getElem_eq_getD (h := hj)]
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact hp.rel_getElem_of_lt hi hj h
  · rw [Nat.and_comm xs[i.val] xs[j.val]]
    exact hp.rel_getElem_of_lt hj hi h

end PEqualNP.Research.PlaneCase35FourthOperandMatchingProof
open PEqualNP.Research.PlaneCase35FourthOperandMatchingProof in
theorem PEqualNP.Research.PlaneCase35FourthOperandMatching :
  let positive : List Nat := [35185512947713, 35185512947714, 43982746820616, 43982746821120, 67125250, 17596481028100, 16400, 17408, 17613660913668, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 69632, 11614195679233, 2748779200528, 2748779200544, 42331197800576, 67371010, 262176, 4295229504, 17592186306816, 20345260605444, 2753074561088, 42331198193792, 2748913811968, 3298670149640, 42880954531968, 20890721976576, 3298535932928, 2097168, 17592188141824, 136315392, 2099200, 4194336, 138412544, 4195328, 4198400, 137514450945, 4303355968, 8389632, 8390656, 3307208704002, 42880970260608, 3298551662592, 3298551664640, 274978570241, 17630874304516, 17592219599104, 33558528]
  let negative : Fin 7 → Nat := fun r => ([21445519479302, 21445511154182, 21445511154182, 21445511154182, 21445511154182, 21445511154182, 21445511154182] : List Nat).getD r.val 0
  let packs : Fin 7 → List Nat := fun r =>
    ([[33558528, 3298551664640, 8390656, 4303355968, 4198400, 136315392, 8389632, 20890721976576, 3298670149640, 2748913811968, 67371010, 2748779200544, 2748779200528, 137514450945, 69632, 17613660913668, 17596481028100, 42880954531968], [17630874304516, 3298551662592, 8390656, 138412544, 2099200, 3298535932928, 20890721976576, 2748913811968, 67371010, 2748779200544, 11614195679233, 69632, 4295032896, 2748779200528, 3298670149640, 34816, 17596481028100, 42880954531968], [35185512947714, 17596481028100, 34816, 4295032896, 69632, 11614195679233, 2748779200528, 2748779200544, 67371010, 2748913811968, 3298670149640, 20890721976576, 3298535932928, 2099200, 138412544, 8390656, 3298551662592, 17630874304516], [67125250, 34816, 4295032896, 69632, 11614195679233, 2748779200528, 2748779200544, 67371010, 2748913811968, 3298670149640, 42880954531968, 20890721976576, 3298535932928, 2099200, 138412544, 8390656, 3298551662592, 17630874304516], [17596481028100, 34816, 65552, 4295032896, 69632, 11614195679233, 2748779200544, 67371010, 2748913811968, 3298670149640, 42880954531968, 20890721976576, 3298535932928, 2099200, 138412544, 8390656, 3298551662592, 17630874304516], [17596481028100, 34816, 4295032896, 69632, 11614195679233, 2748779200528, 2748779200544, 67371010, 20345260605444, 3298670149640, 42880954531968, 20890721976576, 3298535932928, 2099200, 138412544, 8390656, 3298551662592, 17630874304516], [17596481028100, 34816, 134283272, 4295032896, 69632, 11614195679233, 2748779200528, 2748779200544, 67371010, 2748913811968, 42880954531968, 20890721976576, 3298535932928, 2099200, 138412544, 8390656, 3298551662592, 17630874304516]] : List (List Nat)).getD r.val []
  let packed := fun (r : Fin 7) (i : Fin 18) => (packs r).getD i.val 0
  ∀ (a b : Nat),
  let hit := fun (m x : Nat) => decide (m &&& x = m)
  let ext := fun (x : Nat) => if hit a x || hit b x then x ||| 2^46 else x
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C →
    (∀ p ∈ positive, C.eval ((List.range 47).map (fun j => (ext p).testBit j)) = true) →
    (∀ r, C.eval ((List.range 47).map (fun j => (ext (negative r)).testBit j)) = false) →
    (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length ≤ 16 →
    ∀ r, hit a (negative r) = false ∧ hit b (negative r) = false ∧
      ∃ i j : Fin 18, i ≠ j ∧ ∀ k : Fin 18,
        (hit a (packed r k) = true ↔ k = i) ∧ (hit b (packed r k) = true ↔ k = j) := by
  intro positive negative packs packed a b hit ext C hm hp hn budget r
  let z (x : Nat) := hit a x || hit b x
  let add (x : Nat) (v : Bool) := if v then x ||| 2^46 else x
  have inc : ∀ t i, packed t i ∈ positive := by
    intro t
    fin_cases t <;> decide
  have contained : ∀ t i j, i ≠ j →
      (packed t i &&& packed t j) &&& negative t = packed t i &&& packed t j := by decide
  have absorb : ∀ t i j, i ≠ j → ∀ u v w : Bool, (u && v && !w) = false →
      ((add (packed t i) u &&& add (packed t j) v) &&& add (negative t) w) =
        (add (packed t i) u &&& add (packed t j) v) := by
    intro t i j hij u v w h
    have low : ∀ t i, (packed t i).testBit 46 = false := by
      intro t
      fin_cases t <;> decide
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases e : 46 = k
    · subst k
      cases u <;> cases v <;> cases w <;>
        simp_all only [add, Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Nat.testBit_or,
          Nat.testBit_two_pow_self, Bool.and_false, Bool.false_and, Bool.and_true,
          Bool.or_true, Bool.not_true, Bool.not_false, Bool.true_eq_false]
    · have bits := congrArg (fun x : Nat => x.testBit k) (contained t i j hij)
      cases u <;> cases v <;> cases w <;>
        simpa only [add, Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Nat.testBit_or,
          Nat.testBit_two_pow_of_ne e, Bool.or_false] using bits
  have escaped : ∃ i j : Fin 18, i ≠ j ∧
      (z (packed r i) && z (packed r j) && !z (negative r)) = true := by
    by_contra no
    have bound := pivotCapacity 47 (fun i => ext (packed r i)) (ext (negative r)) C hm
      (fun i => hp _ (inc r i)) (hn r) (fun i j hij => absorb r i j hij _ _ _ (by
        apply Bool.eq_false_iff.mpr
        exact fun h => no ⟨i,j,hij,h⟩))
    omega
  obtain ⟨i,j,ne,escape⟩ := escaped
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at escape
  obtain ⟨⟨hi,hj⟩,hnz⟩ := escape
  change (hit a (negative r) || hit b (negative r)) = false at hnz
  simp only [Bool.or_eq_false_iff] at hnz
  have uniqueHit (m : Nat) (miss : hit m (negative r) = false) (u v : Fin 18)
      (hu : hit m (packed r u) = true) (hv : hit m (packed r v) = true) : u = v := by
    by_contra huv
    change decide (_ = _) = true at hu hv
    have h1 := of_decide_eq_true hu
    have h2 := of_decide_eq_true hv
    have both : m &&& (packed r u &&& packed r v) = m := by
      rw [← Nat.and_assoc, h1, h2]
    have fits : m &&& negative r = m := calc
      _ = (m &&& (packed r u &&& packed r v)) &&& negative r := by rw [both]
      _ = m := by rw [Nat.and_assoc, contained r u v huv, both]
    change decide (_ = _) = false at miss
    simp [fits] at miss
  have finish (u v : Fin 18) (hne : u ≠ v)
      (ha : hit a (packed r u) = true) (hb : hit b (packed r v) = true) :
      ∃ i j : Fin 18, i ≠ j ∧ ∀ k : Fin 18,
        (hit a (packed r k) = true ↔ k = i) ∧ (hit b (packed r k) = true ↔ k = j) := by
    exact ⟨u,v,hne, fun k => ⟨⟨fun h => uniqueHit a hnz.1 k u h ha, fun h => h ▸ ha⟩,
      ⟨fun h => uniqueHit b hnz.2 k v h hb, fun h => h ▸ hb⟩⟩⟩
  refine ⟨hnz.1, hnz.2, ?_⟩
  change (_ || _) = true at hi hj
  rcases Bool.or_eq_true_iff.mp hi with ha | hb <;> rcases Bool.or_eq_true_iff.mp hj with hc | hd
  · exact False.elim (ne (uniqueHit a hnz.1 i j ha hc))
  · exact finish i j ne ha hd
  · exact finish j i ne.symm hc hb
  · exact False.elim (ne (uniqueHit b hnz.2 i j hb hd))
