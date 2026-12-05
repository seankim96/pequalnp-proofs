import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Exact finite operand menu forced by ten tight packings after Case 35 ranks (13,82,2640). -/
namespace PEqualNP.Research.PlaneCase35TenPackingMenuProof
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

end PEqualNP.Research.PlaneCase35TenPackingMenuProof
open PEqualNP.Research.PlaneCase35TenPackingMenuProof in
private theorem matching :
  let positive : List Nat := [52777698992129, 35185512947714, 43982746820616, 43982746821120, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 17592186114048, 20410288701441, 2748779200528, 2748779200544, 42331197800576, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 42331198193792, 2748913811968, 3298670149640, 42880954531968, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 17592190242816, 26525793517569, 4303355968, 8389632, 8390656, 3307208704002, 42880970260608, 3298551662592, 20890737709056, 17867164614657, 38688260100, 33554688, 17592219602944]
  let negative : Fin 10 → Nat := fun r => ([21462959428162, 21445519479302, 21462959428162, 21462959428162, 21462959428162, 21462959428162, 21462959428162, 21462959428162, 21462959428162, 21445519479302] : List Nat).getD r.val 0
  let packs : Fin 10 → List Nat := fun r =>
    ([[17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], [17592219602944, 20890737709056, 8390656, 4303355968, 17592190242816, 136315392, 8389632, 3298535932160, 3298670149640, 2748913811968, 67371010, 2748779200544, 2748779200528, 26525793517569, 17592186114048, 21474869252, 4294983684, 42880954531968], [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 43982746821120], [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 4295032896, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 32800, 3298670149640, 21474869252, 67125250, 42880954531968], [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2753074561088, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 402685960, 21474869252, 67125250, 42880954531968], [17592219602944, 20890737709056, 4303355968, 138412544, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], [17592219602944, 3307208704002, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], [38688260100, 20890737709056, 8390656, 4303355968, 17592190242816, 136315392, 8389632, 3298535932160, 3298670149640, 2748913811968, 67371010, 2748779200544, 2748779200528, 26525793517569, 17592186114048, 21474869252, 4294983684, 42880954531968]] : List (List Nat)).getD r.val []
  let packed := fun (r : Fin 10) (i : Fin 18) => (packs r).getD i.val 0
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
  have size : ∀ t, (packs t).length = 18 := by decide
  have member (t : Fin 10) (i : Fin 18) : packed t i ∈ packs t := by
    change (packs t).getD i.val 0 ∈ packs t
    have hi : i.val < (packs t).length := by rw [size t]; exact i.isLt
    rw [← List.getElem_eq_getD (h := hi)]
    exact List.getElem_mem ..
  have inc : ∀ t i, packed t i ∈ positive := by
    have hs : ∀ t, (packs t).all (fun x => decide (x ∈ positive)) = true := by
      intro t
      fin_cases t <;> decide
    exact fun t i => of_decide_eq_true (List.all_eq_true.mp (hs t) _ (member t i))
  have contained : ∀ t i j, i ≠ j →
      (packed t i &&& packed t j) &&& negative t = packed t i &&& packed t j := by
    have hs : ∀ t, (packs t).Pairwise (fun x y => (x &&& y) &&& negative t = x &&& y) := by
      intro t
      fin_cases t <;> decide
    exact fun t => packInter _ _ (size t) (hs t)
  have absorb : ∀ t i j, i ≠ j → ∀ u v w : Bool, (u && v && !w) = false →
      ((add (packed t i) u &&& add (packed t j) v) &&& add (negative t) w) =
        (add (packed t i) u &&& add (packed t j) v) := by
    intro t i j hij u v w h
    have low : ∀ t i, (packed t i).testBit 46 = false := by
      have hs : ∀ t, (packs t).all (fun x => !x.testBit 46) = true := by
        intro t
        fin_cases t <;> decide
      intro t i
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp (hs t) _ (member t i)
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

private def submasks : Nat → Nat → List Nat
  | 0, _ => [0]
  | w+1, c =>
    let tail := submasks w (c/2)
    if c%2 = 0 then tail.map (2*·)
    else tail.map (2*·) ++ tail.map (fun t => 2*t+1)

private theorem memSub (w c m : Nat) (hc : c < 2^w) (fits : m &&& c = m) :
    m ∈ submasks w c := by
  induction w generalizing c m with
  | zero =>
    have : c = 0 := by simpa using hc
    subst c
    simp at fits
    simp [submasks, ← fits]
  | succ w ih =>
    rw [Nat.pow_succ] at hc
    have half := ih (c/2) (m/2) (by omega) (by rw [← Nat.and_div_two, fits])
    by_cases even : m % 2 = 0
    · have hm : m ∈ (submasks w (c/2)).map (2*·) :=
        List.mem_map.mpr ⟨_, half, by omega⟩
      by_cases h : c % 2 = 0 <;> simp [submasks,h,hm]
    · have odd : (m &&& c) % 2 = 1 := by rw [fits]; omega
      have h := (Nat.and_mod_two_eq_one.mp odd).2
      simp only [submasks, h, Nat.one_ne_zero, ite_false, List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨_, half, by omega⟩)

private def packedMenu : List Nat := [1, 8, 16, 32, 128, 256, 1024, 2048, 16384, 32772, 65536, 69632, 131088, 131104, 262144, 524288, 524800, 1048584, 1048704, 1048832, 2097152, 2097664, 4194304, 4198400, 8388672, 16777216, 16781312, 33554432, 33558528, 67108865, 134217736, 134742016, 134742528, 135266312, 136314880, 136315392, 4295000068, 4303355968, 17179869188, 17179901956, 21474836484, 21474869252, 549755813904, 549755813920, 549755944976, 549755944992, 549756338176, 549756338688, 549890555904, 549890556416, 1099511627784, 1099511627904, 1099511628032, 1099512676360, 1099512676480, 1099512676608, 1099528404992, 1099528409088, 1099645845512, 1099646894088, 2199023255560, 2199023255568, 2199023255584, 2199023255680, 2199023255808, 2199023386640, 2199023386656, 2199023779840, 2199023780352, 2199024304136, 2199024304256, 2199024304384, 2199040032768, 2199040036864, 2199157473288, 2199157997568, 2199157998080, 2199158521864, 2748779069456, 2748779069472, 2748779200528, 2748779200544, 2748779593728, 2748779594240, 2748913811456, 2748913811968, 3298534883336, 3298534883456, 3298534883584, 3298535931912, 3298535932032, 3298535932160, 3298551660544, 3298551664640, 3298669101064, 3298670149640, 4398046511104, 4398046511232, 4398047559680, 4398047559808, 5497558138880, 5497558139008, 5497559187456, 5497559187584, 6597069766656, 6597069766784, 6597070815232, 6597070815360, 7696581394432, 7696581394560, 7696582443008, 7696582443136, 17592186044417, 17592186109952, 17592186114048, 17592190238720, 17592190242816, 17592202821632, 17592202825728, 17592219598848, 17592219602944, 17592253153281, 18691714449408, 18691714453504, 19791226077184, 19791226081280, 20890737704960, 20890737709056, 35184372088832, 35184372088960, 35184373137408, 35184373137536, 36283883716608, 36283883716736, 36283884765184, 36283884765312, 37383395344384, 37383395344512, 37383396392960, 37383396393088, 38482906972160, 38482906972288, 38482908020736, 38482908020864, 39582418599936, 39582418600064, 39582419648512, 39582419648640, 40681930227712, 40681930227840, 40681931276288, 40681931276416, 41781441855488, 41781441855616, 41781442904064, 41781442904192, 42880953483264, 42880953483392, 42880954531840, 42880954531968]
private def passes (m : Nat) := decide (m &&& 21462959428162 = m) || decide (m &&& 21445519479302 = m) || decide (m ∈ packedMenu)
private abbrev completeMask (c : Nat) := (submasks 46 c).all passes = true
private theorem completeMask0 : completeMask 0 := by decide
private theorem completeMask1 : completeMask 1024 := by decide
private theorem completeMask2 : completeMask 2048 := by decide
private theorem completeMask3 : completeMask 16384 := by decide
private theorem completeMask4 : completeMask 32768 := by decide
private theorem completeMask5 : completeMask 262144 := by decide
private theorem completeMask6 : completeMask 8388608 := by decide
private theorem completeMask7 : completeMask 67108864 := by decide
private theorem completeMask8 : completeMask 67108866 := by decide
private theorem completeMask9 : completeMask 134217728 := by decide
private theorem completeMask10 : completeMask 134218240 := by decide
private theorem completeMask11 : completeMask 136315392 := by decide
private theorem completeMask12 : completeMask 4294967296 := by decide
private theorem completeMask13 : completeMask 4294967300 := by decide
private theorem completeMask14 : completeMask 4294967360 := by decide
private theorem completeMask15 : completeMask 4303355968 := by decide
private theorem completeMask16 : completeMask 21474869252 := by decide
private theorem completeMask17 : completeMask 2199023255552 := by decide
private theorem completeMask18 : completeMask 2199157473280 := by decide
private theorem completeMask19 : completeMask 2748779069440 := by decide
private theorem completeMask20 : completeMask 2748779200512 := by decide
private theorem completeMask21 : completeMask 2748779200528 := by decide
private theorem completeMask22 : completeMask 2748779200544 := by decide
private theorem completeMask23 : completeMask 2748913811968 := by decide
private theorem completeMask24 : completeMask 3298534883328 := by decide
private theorem completeMask25 : completeMask 3298535931904 := by decide
private theorem completeMask26 : completeMask 3298535932160 := by decide
private theorem completeMask27 : completeMask 3298670149640 := by decide
private theorem completeMask28 : completeMask 17592186044416 := by decide
private theorem completeMask29 : completeMask 17592186048512 := by decide
private theorem completeMask30 : completeMask 17592186114048 := by decide
private theorem completeMask31 : completeMask 17592190242816 := by decide
private theorem completeMask32 : completeMask 17592219602944 := by decide
private theorem completeMask33 : completeMask 17592253153281 := by decide
private theorem completeMask34 : completeMask 19791209299968 := by decide
private theorem completeMask35 : completeMask 20890737709056 := by decide
private theorem completeMask36 : completeMask 42880954531968 := by decide

private def requiredMasks : List Nat := [1, 8, 16, 32, 256, 1024, 2048, 16384, 32772, 65536, 131088, 262144, 524288, 1048832, 2097152, 2097664, 4194304, 8388672, 16777216, 33554432, 67108865, 134217736, 136314880, 136315392, 4295000068, 4303355968, 17179869188, 17179901956, 21474836484, 21474869252, 549755813904, 549755944976, 549756338176, 1099511628032, 1099512676608, 1099528404992, 2199023255568, 2199023255808, 2199023386640, 2199023779840, 2199024304384, 2199040032768, 2748779069456, 2748779200528, 2748779593728, 3298534883584, 3298535932160, 3298551660544, 17592186044417, 17592253153281, 35184372088832]
private def missing2 : List Nat := [128, 1048704, 1099511627904, 1099512676480, 2199023255680, 2199024304256, 3298534883456, 3298535932032, 4398046511104, 4398046511232, 4398047559680, 4398047559808, 5497558138880, 5497558139008, 5497559187456, 5497559187584, 6597069766656, 6597069766784, 6597070815232, 6597070815360, 7696581394432, 7696581394560, 7696582443008, 7696582443136, 35184372088960, 35184373137408, 35184373137536, 36283883716608, 36283883716736, 36283884765184, 36283884765312, 37383395344384, 37383395344512, 37383396392960, 37383396393088, 38482906972160, 38482906972288, 38482908020736, 38482908020864, 39582418599936, 39582418600064, 39582419648512, 39582419648640, 40681930227712, 40681930227840, 40681931276288, 40681931276416, 41781441855488, 41781441855616, 41781442904064, 41781442904192, 42880953483264, 42880953483392, 42880954531840, 42880954531968]
private theorem disjoint2 : missing2.all (fun m => ([17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 43982746821120] : List Nat).all (fun x => decide (m &&& x ≠ m))) = true := by decide
private def missing3 : List Nat := [69632, 17592186109952, 17592186114048]
private theorem disjoint3 : missing3.all (fun m => ([17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 4295032896, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968] : List Nat).all (fun x => decide (m &&& x ≠ m))) = true := by decide
private def missing4 : List Nat := [131104, 549755813920, 549755944992, 2199023255584, 2199023386656, 2748779069472, 2748779200544]
private theorem disjoint4 : missing4.all (fun m => ([17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 32800, 3298670149640, 21474869252, 67125250, 42880954531968] : List Nat).all (fun x => decide (m &&& x ≠ m))) = true := by decide
private def missing5 : List Nat := [524800, 134742016, 134742528, 549756338688, 549890555904, 549890556416, 2199023780352, 2199157997568, 2199157998080, 2748779594240, 2748913811456, 2748913811968]
private theorem disjoint5 : missing5.all (fun m => ([17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2753074561088, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968] : List Nat).all (fun x => decide (m &&& x ≠ m))) = true := by decide
private def missing6 : List Nat := [1048584, 135266312, 1099511627784, 1099512676360, 1099645845512, 1099646894088, 2199023255560, 2199024304136, 2199157473288, 2199158521864, 3298534883336, 3298535931912, 3298669101064, 3298670149640]
private theorem disjoint6 : missing6.all (fun m => ([17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 402685960, 21474869252, 67125250, 42880954531968] : List Nat).all (fun x => decide (m &&& x ≠ m))) = true := by decide
private def missing7 : List Nat := [4198400, 17592190238720, 17592190242816]
private theorem disjoint7 : missing7.all (fun m => ([17592219602944, 20890737709056, 4303355968, 138412544, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968] : List Nat).all (fun x => decide (m &&& x ≠ m))) = true := by decide
private def missing8 : List Nat := [16781312, 1099528409088, 2199040036864, 3298551664640, 17592202821632, 17592202825728, 18691714449408, 18691714453504, 19791226077184, 19791226081280, 20890737704960, 20890737709056]
private theorem disjoint8 : missing8.all (fun m => ([17592219602944, 3307208704002, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968] : List Nat).all (fun x => decide (m &&& x ≠ m))) = true := by decide
private def missing9 : List Nat := [33558528, 17592219598848, 17592219602944]
private theorem disjoint9 : missing9.all (fun m => ([38688260100, 20890737709056, 8390656, 4303355968, 17592190242816, 136315392, 8389632, 3298535932160, 3298670149640, 2748913811968, 67371010, 2748779200544, 2748779200528, 26525793517569, 17592186114048, 21474869252, 4294983684, 42880954531968] : List Nat).all (fun x => decide (m &&& x ≠ m))) = true := by decide
private theorem classify : packedMenu.all (fun m => requiredMasks.contains m || (missing2.contains m || (missing3.contains m || (missing4.contains m || (missing5.contains m || (missing6.contains m || (missing7.contains m || (missing8.contains m || (missing9.contains m))))))))) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Research.PlaneCase35TenPackingMenu :
  let positive : List Nat := [52777698992129, 35185512947714, 43982746820616, 43982746821120, 67125250, 4294983684, 16400, 17408, 21474869252, 402685960, 32800, 34816, 134283272, 65552, 4295032896, 17592186114048, 20410288701441, 2748779200528, 2748779200544, 42331197800576, 67371010, 262176, 4295229504, 262400, 2753074561028, 2753074561088, 42331198193792, 2748913811968, 3298670149640, 42880954531968, 3298535932160, 3298535932928, 2097168, 2097408, 136315392, 2099200, 4194336, 138412544, 4195328, 17592190242816, 26525793517569, 4303355968, 8389632, 8390656, 3307208704002, 42880970260608, 3298551662592, 20890737709056, 17867164614657, 38688260100, 33554688, 17592219602944]
  let negative : Fin 10 → Nat := fun r => ([21462959428162, 21445519479302, 21462959428162, 21462959428162, 21462959428162, 21462959428162, 21462959428162, 21462959428162, 21462959428162, 21445519479302] : List Nat).getD r.val 0
  let packs : Fin 10 → List Nat := fun r =>
    ([[17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], [17592219602944, 20890737709056, 8390656, 4303355968, 17592190242816, 136315392, 8389632, 3298535932160, 3298670149640, 2748913811968, 67371010, 2748779200544, 2748779200528, 26525793517569, 17592186114048, 21474869252, 4294983684, 42880954531968], [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 43982746821120], [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 4295032896, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 32800, 3298670149640, 21474869252, 67125250, 42880954531968], [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2753074561088, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], [17592219602944, 20890737709056, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 402685960, 21474869252, 67125250, 42880954531968], [17592219602944, 20890737709056, 4303355968, 138412544, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], [17592219602944, 3307208704002, 4303355968, 17592190242816, 136315392, 3298535932928, 3298535932160, 2748913811968, 4295229504, 2748779200528, 20410288701441, 17592186114048, 34816, 2748779200544, 3298670149640, 21474869252, 67125250, 42880954531968], [38688260100, 20890737709056, 8390656, 4303355968, 17592190242816, 136315392, 8389632, 3298535932160, 3298670149640, 2748913811968, 67371010, 2748779200544, 2748779200528, 26525793517569, 17592186114048, 21474869252, 4294983684, 42880954531968]] : List (List Nat)).getD r.val []
  let packed := fun (r : Fin 10) (i : Fin 18) => (packs r).getD i.val 0
  ∀ (a b : Nat),
  let hit := fun (m x : Nat) => decide (m &&& x = m)
  let ext := fun (x : Nat) => if hit a x || hit b x then x ||| 2^46 else x
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C →
    (∀ p ∈ positive, C.eval ((List.range 47).map (fun j => (ext p).testBit j)) = true) →
    (∀ r, C.eval ((List.range 47).map (fun j => (ext (negative r)).testBit j)) = false) →
    (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length ≤ 16 →
    let allowed : List Nat := [1, 8, 16, 32, 256, 1024, 2048, 16384, 32772, 65536, 131088, 262144, 524288, 1048832, 2097152, 2097664, 4194304, 8388672, 16777216, 33554432, 67108865, 134217736, 136314880, 136315392, 4295000068, 4303355968, 17179869188, 17179901956, 21474836484, 21474869252, 549755813904, 549755944976, 549756338176, 1099511628032, 1099512676608, 1099528404992, 2199023255568, 2199023255808, 2199023386640, 2199023779840, 2199024304384, 2199040032768, 2748779069456, 2748779200528, 2748779593728, 3298534883584, 3298535932160, 3298551660544, 17592186044417, 17592253153281, 35184372088832]
    a ∈ allowed ∧ b ∈ allowed ∧ a ≠ b ∧
    (∀ r, ∃ i j : Fin 18, i ≠ j ∧ ∀ k : Fin 18,
      (hit a (packed r k) = true ↔ k = i) ∧ (hit b (packed r k) = true ↔ k = j)) := by
  intro positive negative packs packed a b hit ext C hm hp hn budget allowed
  let menu := packedMenu
  have h := matching a b C hm hp hn budget
  let common (i j : Fin 18) := packed 0 i &&& packed 1 j
  have small : ∀ i j, common i j < 2^46 := by decide
  have checked : ∀ i j, (submasks 46 (common i j)).all (fun m =>
      hit m (negative 0) || hit m (negative 1) || decide (m ∈ menu)) = true := by
    intro i j
    change completeMask (common i j)
    have choices : ∀ (u v : Fin 18), common u v ∈ ([0, 1024, 2048, 16384, 32768, 262144, 8388608, 67108864, 67108866, 134217728, 134218240, 136315392, 4294967296, 4294967300, 4294967360, 4303355968, 21474869252, 2199023255552, 2199157473280, 2748779069440, 2748779200512, 2748779200528, 2748779200544, 2748913811968, 3298534883328, 3298535931904, 3298535932160, 3298670149640, 17592186044416, 17592186048512, 17592186114048, 17592190242816, 17592219602944, 17592253153281, 19791209299968, 20890737709056, 42880954531968] : List Nat) := by
      intro u
      fin_cases u <;> decide
    have mem := choices i j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
    · rw [e]
      exact completeMask0
    · rw [e]
      exact completeMask1
    · rw [e]
      exact completeMask2
    · rw [e]
      exact completeMask3
    · rw [e]
      exact completeMask4
    · rw [e]
      exact completeMask5
    · rw [e]
      exact completeMask6
    · rw [e]
      exact completeMask7
    · rw [e]
      exact completeMask8
    · rw [e]
      exact completeMask9
    · rw [e]
      exact completeMask10
    · rw [e]
      exact completeMask11
    · rw [e]
      exact completeMask12
    · rw [e]
      exact completeMask13
    · rw [e]
      exact completeMask14
    · rw [e]
      exact completeMask15
    · rw [e]
      exact completeMask16
    · rw [e]
      exact completeMask17
    · rw [e]
      exact completeMask18
    · rw [e]
      exact completeMask19
    · rw [e]
      exact completeMask20
    · rw [e]
      exact completeMask21
    · rw [e]
      exact completeMask22
    · rw [e]
      exact completeMask23
    · rw [e]
      exact completeMask24
    · rw [e]
      exact completeMask25
    · rw [e]
      exact completeMask26
    · rw [e]
      exact completeMask27
    · rw [e]
      exact completeMask28
    · rw [e]
      exact completeMask29
    · rw [e]
      exact completeMask30
    · rw [e]
      exact completeMask31
    · rw [e]
      exact completeMask32
    · rw [e]
      exact completeMask33
    · rw [e]
      exact completeMask34
    · rw [e]
      exact completeMask35
    · rw [e]
      exact completeMask36
  obtain ⟨i,j,ne,first⟩ := (h 0).2.2
  obtain ⟨u,v,_,second⟩ := (h 1).2.2
  have inside (m : Nat) (k l : Fin 18) (x : hit m (packed 0 k) = true)
      (y : hit m (packed 1 l) = true) (e : hit m (negative 0) = false)
      (f : hit m (negative 1) = false) : m ∈ menu := by
    change decide (_ = _) = true at x y
    have fit : m &&& common k l = m := by
      dsimp only [common]
      rw [← Nat.and_assoc, of_decide_eq_true x, of_decide_eq_true y]
    have val := List.all_eq_true.mp (checked k l) m (memSub 46 _ _ (small k l) fit)
    simpa [e,f] using val
  have narrow (m : Nat) (hm : m ∈ menu) (meets : ∀ r, ∃ i, hit m (packed r i) = true) : m ∈ allowed := by
    have which := List.all_eq_true.mp classify m hm
    simp only [Bool.or_eq_true, List.contains_iff_mem] at which
    rcases which with h | h | h | h | h | h | h | h | h
    · exact h
    · obtain ⟨i, hi⟩ := meets 2
      have hlen : (packs 2).length = 18 := by decide
      have idx : i.val < (packs 2).length := by rw [hlen]; exact i.isLt
      have row : packed 2 i ∈ packs 2 := by
        change (packs 2).getD i.val 0 ∈ _
        rw [← List.getElem_eq_getD (h := idx)]
        exact List.getElem_mem ..
      exact False.elim (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint2 m h) _ row) (of_decide_eq_true hi))
    · obtain ⟨i, hi⟩ := meets 3
      have hlen : (packs 3).length = 18 := by decide
      have idx : i.val < (packs 3).length := by rw [hlen]; exact i.isLt
      have row : packed 3 i ∈ packs 3 := by
        change (packs 3).getD i.val 0 ∈ _
        rw [← List.getElem_eq_getD (h := idx)]
        exact List.getElem_mem ..
      exact False.elim (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint3 m h) _ row) (of_decide_eq_true hi))
    · obtain ⟨i, hi⟩ := meets 4
      have hlen : (packs 4).length = 18 := by decide
      have idx : i.val < (packs 4).length := by rw [hlen]; exact i.isLt
      have row : packed 4 i ∈ packs 4 := by
        change (packs 4).getD i.val 0 ∈ _
        rw [← List.getElem_eq_getD (h := idx)]
        exact List.getElem_mem ..
      exact False.elim (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint4 m h) _ row) (of_decide_eq_true hi))
    · obtain ⟨i, hi⟩ := meets 5
      have hlen : (packs 5).length = 18 := by decide
      have idx : i.val < (packs 5).length := by rw [hlen]; exact i.isLt
      have row : packed 5 i ∈ packs 5 := by
        change (packs 5).getD i.val 0 ∈ _
        rw [← List.getElem_eq_getD (h := idx)]
        exact List.getElem_mem ..
      exact False.elim (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint5 m h) _ row) (of_decide_eq_true hi))
    · obtain ⟨i, hi⟩ := meets 6
      have hlen : (packs 6).length = 18 := by decide
      have idx : i.val < (packs 6).length := by rw [hlen]; exact i.isLt
      have row : packed 6 i ∈ packs 6 := by
        change (packs 6).getD i.val 0 ∈ _
        rw [← List.getElem_eq_getD (h := idx)]
        exact List.getElem_mem ..
      exact False.elim (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint6 m h) _ row) (of_decide_eq_true hi))
    · obtain ⟨i, hi⟩ := meets 7
      have hlen : (packs 7).length = 18 := by decide
      have idx : i.val < (packs 7).length := by rw [hlen]; exact i.isLt
      have row : packed 7 i ∈ packs 7 := by
        change (packs 7).getD i.val 0 ∈ _
        rw [← List.getElem_eq_getD (h := idx)]
        exact List.getElem_mem ..
      exact False.elim (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint7 m h) _ row) (of_decide_eq_true hi))
    · obtain ⟨i, hi⟩ := meets 8
      have hlen : (packs 8).length = 18 := by decide
      have idx : i.val < (packs 8).length := by rw [hlen]; exact i.isLt
      have row : packed 8 i ∈ packs 8 := by
        change (packs 8).getD i.val 0 ∈ _
        rw [← List.getElem_eq_getD (h := idx)]
        exact List.getElem_mem ..
      exact False.elim (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint8 m h) _ row) (of_decide_eq_true hi))
    · obtain ⟨i, hi⟩ := meets 9
      have hlen : (packs 9).length = 18 := by decide
      have idx : i.val < (packs 9).length := by rw [hlen]; exact i.isLt
      have row : packed 9 i ∈ packs 9 := by
        change (packs 9).getD i.val 0 ∈ _
        rw [← List.getElem_eq_getD (h := idx)]
        exact List.getElem_mem ..
      exact False.elim (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp disjoint9 m h) _ row) (of_decide_eq_true hi))
  have hitsA (r : Fin 10) : ∃ i, hit a (packed r i) = true := by
    obtain ⟨i,j,_,cases⟩ := (h r).2.2
    exact ⟨i,(cases i).1.mpr rfl⟩
  have hitsB (r : Fin 10) : ∃ j, hit b (packed r j) = true := by
    obtain ⟨i,j,_,cases⟩ := (h r).2.2
    exact ⟨j,(cases j).2.mpr rfl⟩
  refine ⟨narrow a (inside a i u ((first i).1.mpr rfl) ((second u).1.mpr rfl) (h 0).1 (h 1).1) hitsA,
    narrow b (inside b j v ((first j).2.mpr rfl) ((second v).2.mpr rfl) (h 0).2.1 (h 1).2.1) hitsB, ?_, fun r => (h r).2.2⟩
  intro eq
  have hb : hit b (packed 0 i) = true := eq ▸ (first i).1.mpr rfl
  exact ne ((first i).2.mp hb)
