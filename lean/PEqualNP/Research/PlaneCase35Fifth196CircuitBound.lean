import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Case 35 at OR ranks (9,464,2514,3535,196). Two negative rows force a 16-OR suffix by a joint packing of 17 positive rows. -/
namespace PEqualNP.Research.PlaneCase35Fifth196CircuitBound.Core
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

end PEqualNP.Research.PlaneCase35Fifth196CircuitBound.Core
open PEqualNP.Research.PlaneCase35Fifth196CircuitBound.Core in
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

namespace PEqualNP.Research.PlaneCase35Fifth196CircuitBound.Core
private def positiveRows : List Nat := [35185512947713, 35185512947714, 43982746820616, 43982746821120, 67125250, 4294983684, 16400, 70368744195072, 140758963224580, 402685960, 70368744210464, 34816, 134283272, 65552, 4295032896, 35184372158464, 2818102657025, 143486267555856, 73117523378208, 24739011756160, 67371010, 70368744439840, 4295229504, 262400, 11549167583236, 11549167583296, 24739012149376, 2748913811968, 3298670149640, 25288768487552, 3298535932160, 73667280110592, 2097168, 2097408, 136315392, 2099200, 87960934416416, 17592324456960, 87960934417408, 52776562331648, 137514450945, 4303355968, 70368752567296, 8390656, 3307208704002, 25288784216192, 3298551662592, 38482923753472, 274978570241, 38688260100, 33554688, 35184405647360]
private def negativeRows : List Nat := [38504852673089, 39037093173824]
private def pack0 : List Nat := [35184405647360, 38482923753472, 4303355968, 136315392, 3298535932160, 52776562331648, 4295229504, 2748913811968, 35184372158464, 34816, 3298670149640, 73667280110592, 16400, 140758963224580, 67125250, 43982746821120]
private def pack1 : List Nat := [35184405647360, 38482923753472, 8390656, 2099200, 3298535932160, 3298670149640, 2748913811968, 4295229504, 52776562331648, 35184372158464, 34816, 73667280110592, 143486267555856, 4294983684, 2818102657025, 43982746821120]
private def pack2 : List Nat := [35184405647360, 38482923753472, 8390656, 2099200, 3298535932160, 2748913811968, 4295229504, 52776562331648, 2818102657025, 35184372158464, 34816, 3298670149640, 73667280110592, 143486267555856, 4294983684, 67125250, 43982746821120]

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
private theorem packOf (ns xs : List Nat) (m : Nat) (size : xs.length = m)
    (inc : ∀ x ∈ xs, x ∈ positiveRows)
    (pair : xs.Pairwise (fun x y => ns.any (fun n =>
      decide ((x &&& y) &&& n = x &&& y)) = true)) : fits ns m := by
  refine ⟨xs, ?_, ?_⟩
  · intro i
    have hi : i.val < xs.length := size ▸ i.isLt
    rw [← List.getElem_eq_getD (h := hi)]
    exact inc _ (List.getElem_mem hi)
  · intro i j ne
    have hi : i.val < xs.length := size ▸ i.isLt
    have hj : j.val < xs.length := size ▸ j.isLt
    rw [← List.getElem_eq_getD (h := hi), ← List.getElem_eq_getD (h := hj)]
    rcases lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with h | h
    · exact pair.rel_getElem_of_lt hi hj h
    · have swap (a b : Nat) (pr : ns.any (fun n => decide ((a &&& b) &&& n = a &&& b)) = true) :
          ns.any (fun n => decide ((b &&& a) &&& n = b &&& a)) = true := by
        rw [Nat.and_comm b a]
        exact pr
      exact swap _ _ (pair.rel_getElem_of_lt hj hi h)

private theorem cert0 : fits [38504852673089] 16 := by
  apply packOf _ pack0 _ (by decide)
  · have h : pack0.all (fun x => positiveRows.contains x) = true := by decide
    intro x hx
    simpa using List.all_eq_true.mp h x hx
  · decide
private theorem cert1 : fits [39037093173824] 16 := by
  apply packOf _ pack1 _ (by decide)
  · have h : pack1.all (fun x => positiveRows.contains x) = true := by decide
    intro x hx
    simpa using List.all_eq_true.mp h x hx
  · decide
private theorem cert2 : fits [38504852673089, 39037093173824] 17 := by
  apply packOf _ pack2 _ (by decide)
  · have h : pack2.all (fun x => positiveRows.contains x) = true := by decide
    intro x hx
    simpa using List.all_eq_true.mp h x hx
  · decide
end PEqualNP.Research.PlaneCase35Fifth196CircuitBound.Core
open PEqualNP.Research.PlaneCase35Fifth196CircuitBound.Core in
private theorem signatureLower :
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ p ∈ positiveRows, C.eval ((List.range 48).map (fun j => p.testBit j)) = true) →
    (∀ n ∈ negativeRows, C.eval ((List.range 48).map (fun j => n.testBit j)) = false) →
    16 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  intro C hm hp hn
  obtain ⟨sig,len,bound⟩ := signatureCapacity 48 positiveRows negativeRows C hm hp hn
  by_contra! small
  have single (n : Nat) (h : n ∈ negativeRows) : fits [n] 16 := by
    simp [negativeRows] at h
    rcases h with rfl | rfl
    · exact cert0
    · exact cert1
  have off (n : Nat) (h : n ∈ negativeRows) : sig n = List.replicate (sig n).length false := by
    have a := bound [n] n 16 (by simpa using h) (by simp) (single n h)
    apply allOff
    have := len n
    omega
  let first : Nat := 38504852673089
  have hf : first ∈ negativeRows := by decide
  have a := bound negativeRows first 17 (fun _ => id) (fun n h => by
    rw [off n h, off first hf, len n, len first]) cert2
  have cap := List.count_le_length (a := false) (l := sig first)
  have := len first
  omega

namespace PEqualNP.Research.PlaneCase35Fifth196CircuitBound.Core
private def rawPos : List Nat := [8193, 8194, 8200, 8704, 16386, 16388, 16400, 17408, 32772, 32776, 32800, 34816, 65544, 65552, 65600, 69632, 131073, 131088, 131104, 131200, 262146, 262176, 262208, 262400, 524292, 524352, 524416, 524800, 1048584, 1048704, 1048832, 1049600, 2097168, 2097408, 2097664, 2099200, 4194336, 4194816, 4195328, 4198400, 8388609, 8388672, 8389632, 8390656, 16777218, 16777344, 16779264, 16781312, 33554433, 33554436, 33554688, 33558528]
private def rawNeg : List Nat := [1102401, 1202752]
private def prepared : Nat → List Bool := fun (x : Nat) =>
      let P : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [15, 27]⟩, ⟨.and, [17, 26]⟩, ⟨.and, [13, 26]⟩, ⟨.and, [13, 27]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 24]⟩, ⟨.and, [15, 32]⟩, ⟨.and, [25, 32]⟩, ⟨.and, [0, 17]⟩, ⟨.and, [0, 23]⟩, ⟨.and, [0, 25]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [20, 24]⟩, ⟨.or, [39, 40]⟩, ⟨.and, [7, 41]⟩], 42⟩
      let v := P.wires ((List.range 26).map (fun j => x.testBit j))
      let w := fun i => v.getD i false
      v ++ [(w 19 && w 32) || w 31, w 22 || w 42, w 12 || w 13,
            w 5 || w 10, (w 2 && w 15) || (w 4 && w 17)]
private def bits (x : Nat) := (List.range 48).map (fun j => x.testBit j)
private theorem posRow0 : prepared 8193 = bits 35185512947713 := by decide
private theorem posRow1 : prepared 8194 = bits 35185512947714 := by decide
private theorem posRow2 : prepared 8200 = bits 43982746820616 := by decide
private theorem posRow3 : prepared 8704 = bits 43982746821120 := by decide
private theorem posRow4 : prepared 16386 = bits 67125250 := by decide
private theorem posRow5 : prepared 16388 = bits 4294983684 := by decide
private theorem posRow6 : prepared 16400 = bits 16400 := by decide
private theorem posRow7 : prepared 17408 = bits 70368744195072 := by decide
private theorem posRow8 : prepared 32772 = bits 140758963224580 := by decide
private theorem posRow9 : prepared 32776 = bits 402685960 := by decide
private theorem posRow10 : prepared 32800 = bits 70368744210464 := by decide
private theorem posRow11 : prepared 34816 = bits 34816 := by decide
private theorem posRow12 : prepared 65544 = bits 134283272 := by decide
private theorem posRow13 : prepared 65552 = bits 65552 := by decide
private theorem posRow14 : prepared 65600 = bits 4295032896 := by decide
private theorem posRow15 : prepared 69632 = bits 35184372158464 := by decide
private theorem posRow16 : prepared 131073 = bits 2818102657025 := by decide
private theorem posRow17 : prepared 131088 = bits 143486267555856 := by decide
private theorem posRow18 : prepared 131104 = bits 73117523378208 := by decide
private theorem posRow19 : prepared 131200 = bits 24739011756160 := by decide
private theorem posRow20 : prepared 262146 = bits 67371010 := by decide
private theorem posRow21 : prepared 262176 = bits 70368744439840 := by decide
private theorem posRow22 : prepared 262208 = bits 4295229504 := by decide
private theorem posRow23 : prepared 262400 = bits 262400 := by decide
private theorem posRow24 : prepared 524292 = bits 11549167583236 := by decide
private theorem posRow25 : prepared 524352 = bits 11549167583296 := by decide
private theorem posRow26 : prepared 524416 = bits 24739012149376 := by decide
private theorem posRow27 : prepared 524800 = bits 2748913811968 := by decide
private theorem posRow28 : prepared 1048584 = bits 3298670149640 := by decide
private theorem posRow29 : prepared 1048704 = bits 25288768487552 := by decide
private theorem posRow30 : prepared 1048832 = bits 3298535932160 := by decide
private theorem posRow31 : prepared 1049600 = bits 73667280110592 := by decide
private theorem posRow32 : prepared 2097168 = bits 2097168 := by decide
private theorem posRow33 : prepared 2097408 = bits 2097408 := by decide
private theorem posRow34 : prepared 2097664 = bits 136315392 := by decide
private theorem posRow35 : prepared 2099200 = bits 2099200 := by decide
private theorem posRow36 : prepared 4194336 = bits 87960934416416 := by decide
private theorem posRow37 : prepared 4194816 = bits 17592324456960 := by decide
private theorem posRow38 : prepared 4195328 = bits 87960934417408 := by decide
private theorem posRow39 : prepared 4198400 = bits 52776562331648 := by decide
private theorem posRow40 : prepared 8388609 = bits 137514450945 := by decide
private theorem posRow41 : prepared 8388672 = bits 4303355968 := by decide
private theorem posRow42 : prepared 8389632 = bits 70368752567296 := by decide
private theorem posRow43 : prepared 8390656 = bits 8390656 := by decide
private theorem posRow44 : prepared 16777218 = bits 3307208704002 := by decide
private theorem posRow45 : prepared 16777344 = bits 25288784216192 := by decide
private theorem posRow46 : prepared 16779264 = bits 3298551662592 := by decide
private theorem posRow47 : prepared 16781312 = bits 38482923753472 := by decide
private theorem posRow48 : prepared 33554433 = bits 274978570241 := by decide
private theorem posRow49 : prepared 33554436 = bits 38688260100 := by decide
private theorem posRow50 : prepared 33554688 = bits 33554688 := by decide
private theorem posRow51 : prepared 33558528 = bits 35184405647360 := by decide
private theorem posImage : rawPos.map prepared = positiveRows.map bits := by
  simp only [rawPos, positiveRows, List.map_cons, List.map_nil, posRow0, posRow1, posRow2, posRow3, posRow4, posRow5, posRow6, posRow7, posRow8, posRow9, posRow10, posRow11, posRow12, posRow13, posRow14, posRow15, posRow16, posRow17, posRow18, posRow19, posRow20, posRow21, posRow22, posRow23, posRow24, posRow25, posRow26, posRow27, posRow28, posRow29, posRow30, posRow31, posRow32, posRow33, posRow34, posRow35, posRow36, posRow37, posRow38, posRow39, posRow40, posRow41, posRow42, posRow43, posRow44, posRow45, posRow46, posRow47, posRow48, posRow49, posRow50, posRow51]
private theorem negRow0 : prepared 1102401 = bits 38504852673089 := by decide
private theorem negRow1 : prepared 1202752 = bits 39037093173824 := by decide
private theorem negImage : rawNeg.map prepared = negativeRows.map bits := by
  simp only [rawNeg, negativeRows, List.map_cons, List.map_nil, negRow0, negRow1]
end PEqualNP.Research.PlaneCase35Fifth196CircuitBound.Core
open PEqualNP.Research.PlaneCase35Fifth196CircuitBound.Core in
theorem PEqualNP.Research.PlaneCase35Fifth196CircuitBound :
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
    (∀ p ∈ rawPos, C.eval (prepared p) = true) →
    (∀ n ∈ rawNeg, C.eval (prepared n) = false) →
    16 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  intro C hm hp hn
  apply signatureLower C hm
  · intro p h
    have mem := List.mem_map_of_mem (f := bits) h
    rw [← posImage] at mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
    change C.eval (bits p) = true
    rw [← eq]
    exact hp q hq
  · intro n h
    have mem := List.mem_map_of_mem (f := bits) h
    rw [← negImage] at mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
    change C.eval (bits n) = false
    rw [← eq]
    exact hn q hq
