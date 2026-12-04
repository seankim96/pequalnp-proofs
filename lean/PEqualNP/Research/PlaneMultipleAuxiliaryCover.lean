import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Exact cover recurrence for OR budgets after adjoining an arbitrary finite bank of wires on a single-negative projection. -/
namespace PEqualNP.Research.PlaneMultipleAuxiliaryCover.Core
abbrev Col := Nat → Bool
def meet (fs : List Col) : Col := fun x => fs.all (fun w => w x)
def joinTerms (ds : List (List Col)) : Col := fun x => ds.any (fun fs => meet fs x)
def legal (bank fs : List Col) : Prop := ∀ w ∈ fs, w ∈ bank
def zero : Col := fun _ => false
variable {cols : List Col}
def inputs (cols : List Col) : List Col := zero :: cols
def trace (cols : List Col) (outs : List Col) : List Col → Prop :=
  List.rec (fun bank => bank = inputs cols) (fun z _ prev bank =>
    ∃ old : List Col, ∃ args : List (List Col), prev old ∧ args.length ≤ 2 ∧
      (∀ fs ∈ args, legal old fs) ∧ z = joinTerms args ∧ bank = z :: old) outs
private def Good (ns : List Nat) (bank fs : List Col) :=
  legal bank fs ∧ ∀ n ∈ ns, meet fs n = false

private theorem pull (ns : List Nat) (pivot : Nat) (outs : List Col) :
    ∀ bank, trace cols outs bank →
    (∀ w ∈ outs, ∀ n ∈ ns, w n = w pivot) →
    ∀ ds : List (List Col), (∀ f ∈ ds, Good ns bank f) →
    ∃ us : List (List Col), us.length ≤ ds.length + (outs.filter (fun w => !(w pivot))).length ∧
      (∀ f ∈ us, Good ns (inputs cols) f) ∧ ∀ x, joinTerms ds x = true → joinTerms us x = true := by
  classical
  induction outs with
  | nil =>
    intro bank h _ ds hd
    change bank = inputs cols at h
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
    (tr : trace cols outs bank) (hz : zero ∈ bank) (hw : ∀ f ∈ ws, legal bank f) :
    ∃ os bs vs, trace cols os bs ∧ zero ∈ bs ∧ (∀ f ∈ vs, legal bs f) ∧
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
      have ht : trace cols (z :: outs) (z :: bank) :=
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

private theorem selectWires (cols : List Col) (pivot : Nat) (ds : List (List Col))
    (good : ∀ f ∈ ds, Good [pivot] (inputs cols) f) :
    ∃ ids : List (Fin cols.length), ids.length ≤ ds.length ∧
      (∀ i ∈ ids, cols[i] pivot = false) ∧
      ∀ x, joinTerms ds x = true → ids.any (fun i => cols[i] x) = true := by
  induction ds with
  | nil => exact ⟨[],by simp,by simp,by simp [joinTerms]⟩
  | cons f ds ih =>
    obtain ⟨ids,len,clean,cover⟩ := ih (fun t h => good t (by simp [h]))
    have g := good f (by simp)
    obtain ⟨w,hw,neg⟩ := List.all_eq_false.mp (g.2 pivot (by simp))
    rcases List.mem_cons.mp (g.1 w hw) with rfl | mem
    · refine ⟨ids,by simp; omega,clean,?_⟩
      intro x h
      have no : meet f x ≠ true := fun yes => Bool.noConfusion (List.all_eq_true.mp yes zero hw)
      exact cover x (by simpa [joinTerms,no] using h)
    · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
      let j : Fin cols.length := ⟨i,hi⟩
      refine ⟨j :: ids,by simpa using len,?_,?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | ht
        · simpa [j] using neg
        · exact clean k ht
      · intro x h
        rcases Bool.or_eq_true_iff.mp h with hf | ht
        · exact List.any_eq_true.mpr ⟨j,by simp,List.all_eq_true.mp hf _ hw⟩
        · exact Bool.or_eq_true_iff.mpr (Or.inr (cover x ht))

private theorem compileOr (cols : List Col) (head : Fin cols.length)
    (tail : List (Fin cols.length)) : ∃ D : Circuit,
    (∀ g ∈ D.gates, g.op = .or ∧ g.inputs.length = 2) ∧ D.gates.length = tail.length ∧
    (∀ x, ∃ vs : List Bool, D.wires (cols.map (fun w => w x)) =
       cols.map (fun w => w x) ++ vs ∧ vs.length = tail.length) ∧
    ∀ x, D.eval (cols.map (fun w => w x)) = (cols[head] x || tail.any (fun i => cols[i] x)) := by
  induction tail with
  | nil =>
    refine ⟨⟨[],head.val⟩,by simp,rfl,fun x => ⟨[],by simp [Circuit.wires]⟩,?_⟩
    intro x
    simp [Circuit.eval,Circuit.wires,List.getD_eq_getElem?_getD,head.isLt]
  | cons i tail ih =>
    obtain ⟨D,ops,len,ext,eval⟩ := ih
    let g : Gate := ⟨.or,[D.output,i.val]⟩
    let E : Circuit := ⟨D.gates ++ [g],cols.length + D.gates.length⟩
    have stepE (x : Nat) :
        E.wires (cols.map (fun w => w x)) =
        D.wires (cols.map (fun w => w x)) ++ [D.eval (cols.map (fun w => w x)) || cols[i] x] := by
      obtain ⟨vs,he,_⟩ := ext x
      have rd : (D.wires (cols.map (fun w => w x))).getD i.val false = cols[i] x := by
        rw [he,List.getD_append _ _ _ _ (by simp)]
        simp [List.getD_eq_getElem?_getD,i.isLt]
      unfold Circuit.wires
      simp only [E,List.foldl_append,List.foldl_cons,List.foldl_nil]
      change _ ++ [g.op.eval (g.inputs.map (fun j => (D.wires (cols.map (fun w => w x))).getD j false))] = _
      simp only [g,GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id_eq,Bool.or_false,rd]
      rfl
    refine ⟨E,?_,by simp [E,len],?_,?_⟩
    · intro gate hg
      rcases List.mem_append.mp hg with h | h
      · exact ops gate h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨rfl,rfl⟩
    · intro x
      obtain ⟨vs,he,hlen⟩ := ext x
      exact ⟨_,by rw [stepE,he,List.append_assoc],by simp [hlen]⟩
    · intro x
      obtain ⟨vs,he,hlen⟩ := ext x
      have size : (D.wires (cols.map (fun w => w x))).length = E.output := by simp [he,E,hlen,len]
      unfold Circuit.eval
      rw [stepE,← size,List.getD_append_right _ _ _ _ (by omega)]
      simp [eval,Bool.or_left_comm,Bool.or_comm]

private def Cover (cols : List Col) (rows : List Nat) (n m : Nat) : Prop :=
  ∃ fs : List Col, fs.length ≤ m ∧ (∀ f ∈ fs, f ∈ cols ∧ f n = false) ∧
    ∀ p ∈ rows, fs.any (fun f => f p) = true

private def countOr (C : Circuit) := (C.gates.filter isOr).length

private theorem extractCover (cols : List Col) (ps : List Nat) (pivot : Nat)
    (C : Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (hp : ∀ p ∈ ps, C.eval (cols.map (fun w => w p)) = true)
    (hn : C.eval (cols.map (fun w => w pivot)) = false) :
    Cover cols ps pivot (countOr C + 1) := by
  let ws : List (List Col) := cols.map (fun w => [w])
  have initial : ∀ f ∈ ws, legal (inputs cols) f := by
    intro f hf w hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    obtain rfl := List.mem_singleton.mp hw
    exact List.mem_cons_of_mem _ hj
  obtain ⟨os,bs,vs,ht,hz,hw,hl,he⟩ := simulate C.gates [] (inputs cols) ws
    (fun g hg => ⟨by simpa using (mono g hg).1,(mono g hg).2⟩) rfl (by simp [inputs]) initial
  have eqv (x : Nat) : C.eval (cols.map (fun w => w x)) =
      meet (vs.getD C.output [zero]) x := by
    have e := he x
    have ini : values ws x = cols.map (fun w => w x) := by
      simp [values,ws,List.map_map,meet,Function.comp_def]
    rw [ini] at e
    unfold PEqualNP.CircuitLowerBounds.Circuit.eval
    change (C.gates.foldl step _).getD C.output false = _
    rw [e,readVal]
  let fs := vs.getD C.output [zero]
  obtain ⟨ds,len,good,cover⟩ := pull [pivot] pivot os bs ht (by simp) [fs] (by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨readLegal hz hw C.output,by simpa [fs] using (eqv pivot).symm.trans hn⟩)
  obtain ⟨ids,ilen,clean,hit⟩ := selectWires cols pivot ds good
  have yes (p : Nat) (h : p ∈ ps) := hit p (cover p
    (List.any_eq_true.mpr ⟨fs,by simp,(eqv p).symm.trans (hp p h)⟩))
  refine ⟨ids.map (fun i => cols[i]), ?_, ?_, ?_⟩
  · have le := List.length_filter_le (fun w : Col => !(w pivot)) os
    simp [countOr] at *
    omega
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact ⟨List.getElem_mem _,clean i hi⟩
  · intro p h
    simpa [List.any_map,Function.comp_def] using yes p h

private theorem indices (bank terms : List Col) (valid : ∀ w ∈ terms, w ∈ bank) :
    ∃ ids : List (Fin bank.length), ids.map (fun i => bank[i]) = terms := by
  induction terms with
  | nil => exact ⟨[],rfl⟩
  | cons w tail ih =>
    obtain ⟨ids,eq⟩ := ih (fun t ht => valid t (List.mem_cons_of_mem _ ht))
    obtain ⟨i,hi,found⟩ := List.mem_iff_getElem.mp (valid w (by simp))
    exact ⟨⟨i,hi⟩ :: ids,congrArg₂ List.cons found eq⟩

private theorem realizeCover (cols : List Col) (ps : List Nat) (pivot k : Nat) (ne : ps ≠ [])
    (h : Cover cols ps pivot (k+1)) : ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    countOr C ≤ k ∧ (∀ p ∈ ps, C.eval (cols.map (fun w => w p)) = true) ∧
    C.eval (cols.map (fun w => w pivot)) = false := by
  obtain ⟨fs,hlen,hgood,hit⟩ := h
  obtain ⟨ids,rfl⟩ := indices cols fs (fun w hw => (hgood w hw).1)
  cases ids with
  | nil =>
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps ne
    simpa using hit p hp
  | cons i tail =>
    obtain ⟨C,ops,len,_,eval⟩ := compileOr cols i tail
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · intro g hg
      have h := ops g hg
      simp [h.1,h.2]
    · have le := List.length_filter_le isOr C.gates
      simp only [List.length_map,List.length_cons] at hlen
      unfold countOr
      omega
    · intro p hp
      rw [eval]
      simpa [List.any_map,Function.comp_def] using hit p hp
    · rw [eval]
      have h0 := (hgood cols[i] (by simp)).2
      simp [h0,List.any_eq_false]
      exact fun j hj => (hgood cols[j] (List.mem_map.mpr ⟨j,List.mem_cons_of_mem _ hj,rfl⟩)).2

end PEqualNP.Research.PlaneMultipleAuxiliaryCover.Core
open PEqualNP.Research.PlaneMultipleAuxiliaryCover.Core in
theorem PEqualNP.Research.PlaneMultipleAuxiliaryCover : ∀ (base aux : List (Nat → Bool)) (ps : List Nat) (n k : Nat), ps ≠ [] →
  ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length ≤ k ∧
    (∀ p ∈ ps, C.eval ((base ++ aux).map (fun w => w p)) = true) ∧
    C.eval ((base ++ aux).map (fun w => w n)) = false) ↔
    ∃ old paid : Finset (Nat → Bool), old.card + paid.card ≤ k + 1 ∧
      (∀ f ∈ old, f ∈ base ∧ f n = false) ∧
      (∀ f ∈ paid, f ∉ base ∧ f ∈ aux ∧ f n = false) ∧
      ∀ p ∈ ps, (∀ f ∈ paid, f p = false) → ∃ f ∈ old, f p = true) := by
  classical
  intro base aux ps n k ne
  have same : isOr = (fun g : PEqualNP.CircuitLowerBounds.Gate => PEqualNP.CircuitLowerBounds.GateOp.rec
      (motive := fun _ => Bool) false true false (fun _ => false) false g.op) := by
    funext g
    cases g with
    | mk op args => cases op <;> rfl
  rw [← same]
  constructor
  · rintro ⟨C, hm, hk, hp, hn⟩
    obtain ⟨fs, len, valid, hit⟩ := extractCover _ _ _ C hm hp hn
    let old := fs.toFinset.filter (fun w => w ∈ base)
    let paid := fs.toFinset.filter (fun w => w ∉ base)
    have cost : old.card + paid.card = fs.toFinset.card :=
      Finset.card_filter_add_card_filter_not (s := fs.toFinset) (fun w => w ∈ base)
    have cb : countOr C ≤ k := hk
    refine ⟨old, paid, cost.le.trans (fs.toFinset_card_le.trans (by omega)), ?_, ?_, ?_⟩
    · intro f hf
      obtain ⟨mem, oldMem⟩ := Finset.mem_filter.mp hf
      exact ⟨oldMem, (valid f (List.mem_toFinset.mp mem)).2⟩
    · intro f hf
      obtain ⟨mem, fresh⟩ := Finset.mem_filter.mp hf
      have v := valid f (List.mem_toFinset.mp mem)
      exact ⟨fresh, (List.mem_append.mp v.1).resolve_left fresh, v.2⟩
    · intro p hp' miss
      obtain ⟨f, hf, yes⟩ := List.any_eq_true.mp (hit p hp')
      by_cases h : f ∈ base
      · exact ⟨f, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf,h⟩, yes⟩
      · have no := miss f (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf,h⟩)
        simp [yes] at no
  · rintro ⟨old, paid, budget, oldValid, paidValid, cover⟩
    apply realizeCover _ _ _ _ ne
    refine ⟨old.toList ++ paid.toList, by simpa using budget, ?_, ?_⟩
    · intro f hf
      rcases List.mem_append.mp hf with mem | mem
      · have v := oldValid f (Finset.mem_toList.mp mem)
        exact ⟨List.mem_append_left _ v.1, v.2⟩
      · have v := paidValid f (Finset.mem_toList.mp mem)
        exact ⟨List.mem_append_right _ v.2.1, v.2.2⟩
    · intro p hp
      apply List.any_eq_true.mpr
      by_cases paidHit : ∃ f ∈ paid, f p = true
      · obtain ⟨f, hf, yes⟩ := paidHit
        exact ⟨f, List.mem_append_right _ (Finset.mem_toList.mpr hf), yes⟩
      · have miss : ∀ f ∈ paid, f p = false := by
          intro f hf
          cases h : f p with
          | false => rfl
          | true => exact False.elim (paidHit ⟨f,hf,h⟩)
        obtain ⟨f, hf, yes⟩ := cover p hp miss
        exact ⟨f, List.mem_append_left _ (Finset.mem_toList.mpr hf), yes⟩
