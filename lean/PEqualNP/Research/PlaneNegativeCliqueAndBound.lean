import PEqualNP.Defs.MetaComplexityLgpMono

/-! A negative-row clique of size m requires enough binary AND gates to distinguish m colors. -/
namespace PEqualNP.Research.PlaneNegativeCliqueAndBound.Core
open PEqualNP.CircuitLowerBounds
private def step (u : List Bool) (g : Gate) :=
  u ++ [g.op.eval (g.inputs.map fun i => u.getD i false)]
private def dom (u a b : List Bool) :=
  u.length = a.length ∧ u.length = b.length ∧
  ∀ i, u.getD i false = true → a.getD i false = true ∨ b.getD i false = true
private def val (x : List Bool) (g : Gate) :=
  g.op.eval (g.inputs.map fun i => x.getD i false)
private abbrev isAnd (g : Gate) := match g.op with | .and => true | _ => false

private theorem extend {u a b} (g : Gate) (h : dom u a b)
    (hg : val u g = true → val a g = true ∨ val b g = true) :
    dom (step u g) (step a g) (step b g) := by
  obtain ⟨ha,hb,h⟩ := h
  refine ⟨by simp [step,ha],by simp [step,hb],?_⟩
  intro i
  by_cases hi : i < u.length
  · simpa only [step,List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ (ha ▸ hi),
        List.getD_append _ _ _ _ (hb ▸ hi)] using h i
  · unfold step
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega),← ha,← hb]
    cases i - u.length with
    | succ j => simp
    | zero => exact hg

private theorem orStep {u a b} (g : Gate) (ho : g.op = .or) (h : dom u a b) :
    dom (step u g) (step a g) (step b g) := by
  apply extend g h
  simp only [val,ho,GateOp.eval,List.any_map,List.any_eq_true,Function.comp_def,id_eq]
  rintro ⟨j,hj,yes⟩
  rcases h.2.2 j yes with l | r
  · exact Or.inl ⟨j,hj,l⟩
  · exact Or.inr ⟨j,hj,r⟩

private theorem andStep {u a b} (g : Gate) (ho : g.op = .and) (arity : g.inputs.length ≤ 2)
    (h : dom u a b) (eq : a.getD (g.inputs.headD 0) false = b.getD (g.inputs.headD 0) false) :
    dom (step u g) (step a g) (step b g) := by
  apply extend g h
  cases args : g.inputs with
  | nil => simp [val,ho,args,GateOp.eval]
  | cons i tail =>
    simp [args] at eq
    cases hh : tail with
    | nil => simpa [val,ho,args,hh,GateOp.eval] using h.2.2 i
    | cons j more =>
      cases more with
      | cons _ _ => simp [args,hh] at arity
      | nil =>
        simp [val,ho,args,hh,GateOp.eval]
        intro ui uj
        have ai : a.getD i false = true := (h.2.2 i ui).elim id (eq.trans ·)
        exact (h.2.2 j uj).imp (fun v => ⟨ai,v⟩) (fun v => ⟨eq.symm.trans ai,v⟩)

private theorem decode (x y : Nat) (a b : Bool) (h : 2*x + a.toNat = 2*y + b.toNat) :
    x = y ∧ a = b := by
  cases a <;> cases b <;> simp_all [Bool.toNat] <;> omega

/-- Equal colors preserve every positive row dominated by the union of the two rows. -/
private theorem colors {m : Nat} (gs : List Gate)
    (mono : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (neg : Fin m → List Bool) :
    ∃ color : Fin m → Nat, (∀ i, color i < 2^(gs.filter isAnd).length) ∧
      ∀ i j, color i = color j → ∀ u, dom u (neg i) (neg j) →
        dom (gs.foldl step u) (gs.foldl step (neg i)) (gs.foldl step (neg j)) := by
  induction gs generalizing neg with
  | nil => exact ⟨fun _ => 0, by simp, fun _ _ _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨c, bound, protect⟩ := ih (fun x hx => mono x (List.mem_cons_of_mem _ hx))
      (fun i => step (neg i) g)
    obtain ⟨op, arity⟩ := mono g (by simp)
    rcases op with ha | ho
    · let bit (i : Fin m) := (neg i).getD (g.inputs.headD 0) false
      refine ⟨fun i => 2*c i + (bit i).toNat, ?_, ?_⟩
      · intro i
        have hi := bound i
        have small : (bit i).toNat ≤ 1 := by cases bit i <;> decide
        have goal : 2*c i + (bit i).toNat < 2^(gs.filter isAnd).length * 2 := by omega
        simpa [isAnd, ha, pow_succ] using goal
      · intro i j eq u hu
        obtain ⟨e, b⟩ := decode (c i) (c j) (bit i) (bit j) eq
        exact protect i j e _ (andStep g ha arity hu b)
    · exact ⟨c, by simpa [isAnd, ho] using bound,
        fun i j eq u hu => protect i j eq _ (orStep g ho hu)⟩
end PEqualNP.Research.PlaneNegativeCliqueAndBound.Core
open PEqualNP.Research.PlaneNegativeCliqueAndBound.Core in
theorem PEqualNP.Research.PlaneNegativeCliqueAndBound : ∀ (w m : Nat) (neg : Fin m → Fin w → Bool)
  (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 C →
  (∀ i, C.eval (List.ofFn (neg i)) = false) →
  (∀ i j, i ≠ j → ∃ p : Fin w → Bool, C.eval (List.ofFn p) = true ∧
    ∀ x, p x = true → neg i x = true ∨ neg j x = true) →
  m ≤ 2 ^ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
    (motive := fun _ => Bool) true false false (fun _ => false) false g.op)).length := by
  intro w m neg C hm hn cover
  have lift {f j k : Fin w → Bool} (h : ∀ i, f i = true → j i = true ∨ k i = true) :
      dom (List.ofFn f) (List.ofFn j) (List.ofFn k) := by
    refine ⟨by simp,by simp,?_⟩
    intro i
    by_cases hi : i < w
    · simpa [List.getD_eq_getElem?_getD,hi] using h ⟨i,hi⟩
    · simp [List.getD_eq_getElem?_getD,hi]
  have same : isAnd = (fun g : PEqualNP.CircuitLowerBounds.Gate =>
      PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool)
        true false false (fun _ => false) false g.op) := by
    funext g
    cases g with | mk op _ => cases op <;> rfl
  rw [← same]
  obtain ⟨color, bound, protect⟩ := colors C.gates
    (fun g hg => ⟨by simpa using (hm g hg).1, (hm g hg).2⟩) (fun i => List.ofFn (neg i))
  let f : Fin m → Fin (2 ^ (C.gates.filter isAnd).length) := fun i => ⟨color i, bound i⟩
  have inj : Function.Injective f := by
    intro i j eq
    by_contra he
    obtain ⟨p, yes, d⟩ := cover i j he
    have bad := (protect i j (congrArg Fin.val eq) _ (lift d)).2.2 C.output yes
    change C.eval (List.ofFn (neg i)) = true ∨ C.eval (List.ofFn (neg j)) = true at bad
    simp [hn] at bad
  simpa using Fintype.card_le_of_injective f inj
