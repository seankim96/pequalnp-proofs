import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Finset.Card

/-! Case 35, OR ranks (14,220). Its three surviving third grants join the
three pairs of wires 13, 21 and 42. Project the 45 inputs to flags 0, 32
and 19. No initial wire is true on exactly two flags. An AND cannot first
introduce a two-flag pattern, whereas one OR can introduce at most one. -/
namespace PEqualNP.Research.PlaneCase35R220TriangleCost.Core
open PEqualNP.CircuitLowerBounds

private abbrev Sig := Bool × Bool × Bool
private def bot : Sig := (false,false,false)
private def targets : Finset Sig := {(true,true,false),(true,false,true),(false,true,true)}
private def seen (ws : List Sig) := ws.toFinset ∩ targets
private def out (op : GateOp) (xs : List Sig) : Sig :=
  (op.eval (xs.map Prod.fst), op.eval (xs.map (fun x => x.2.1)),
    op.eval (xs.map (fun x => x.2.2)))
private def step (ws : List Sig) (g : Gate) :=
  ws ++ [out g.op (g.inputs.map (fun i => ws.getD i bot))]
private noncomputable def countOr (g : Gate) :=
  GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op

private theorem meet_old (xs : List Sig) (sz : xs.length ≤ 2)
    (h : out .and xs ∈ targets) : out .and xs ∈ xs := by
  cases xs with
  | nil => exact False.elim ((by decide : out .and [] ∉ targets) h)
  | cons a xs =>
    cases xs with
    | nil => exact (by decide : ∀ a : Sig, out .and [a] ∈ [a]) a
    | cons b xs =>
      cases xs with
      | nil =>
        revert h
        obtain ⟨a₁,a₂,a₃⟩ := a
        obtain ⟨d,e,f⟩ := b
        cases a₁ <;> cases a₂ <;> cases a₃ <;> cases d <;> cases e <;> cases f <;> decide
      | cons c xs => simp at sz

private theorem cardStep (ws : List Sig) (g : Gate)
    (mono : (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    (seen (step ws g)).card ≤ (seen ws).card + (if countOr g then 1 else 0) := by
  let args := g.inputs.map (fun i => ws.getD i bot)
  let w := out g.op args
  have memStep (x : Sig) : x ∈ seen (step ws g) ↔ (x ∈ ws ∨ x = w) ∧ x ∈ targets := by
    simp [seen,step,w,args,or_comm]
  rcases mono.1 with hand | hor
  · have incl : seen (step ws g) ⊆ seen ws := by
      intro x hx
      obtain ⟨hx,ht⟩ := (memStep x).mp hx
      apply Finset.mem_inter.mpr
      refine ⟨List.mem_toFinset.mpr ?_,ht⟩
      rcases hx with old | rfl
      · exact old
      · have hw : w ∈ args := by
          rw [show w = out .and args by simp [w,hand]]
          exact meet_old args (by simpa [args] using mono.2) (by simpa [w,hand] using ht)
        obtain ⟨i,_,val⟩ := List.mem_map.mp hw
        by_cases hi : i < ws.length
        · rw [← val]
          simp [List.getD_eq_getElem?_getD,hi]
        · have hb : w = bot := by simpa [List.getD_eq_getElem?_getD,hi] using val.symm
          exact False.elim ((by decide : bot ∉ targets) (hb ▸ ht))
    simpa [countOr,hand] using Finset.card_le_card incl
  · have incl : seen (step ws g) ⊆ insert w (seen ws) := by
      intro x hx
      obtain ⟨hm,ht⟩ := (memStep x).mp hx
      rcases hm with hm | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm,ht⟩)
      · exact Finset.mem_insert_self _ _
    simpa [countOr,hor] using (Finset.card_le_card incl).trans (Finset.card_insert_le w (seen ws))

private theorem budget (gs : List Gate) (ws : List Sig)
    (mono : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    (seen (gs.foldl step ws)).card ≤ (seen ws).card + (gs.filter countOr).length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih =>
    have h := ih (step ws g) (fun _ hg => mono _ (List.mem_cons_of_mem _ hg))
    have bound := cardStep ws g (mono g (by simp))
    cases op : countOr g <;> simp [op] at h bound ⊢ <;> omega

private def run (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map (fun i => ws.getD i false))]
private theorem project (f : Sig → Bool) (hf : f bot = false)
    (hop : ∀ op xs, f (out op xs) = op.eval (xs.map f)) (gs : List Gate) (ws : List Sig) :
    (gs.foldl step ws).map f = gs.foldl run (ws.map f) := by
  have get (w : List Sig) (i : Nat) : (w.map f).getD i false = f (w.getD i bot) := by
    by_cases h : i < w.length <;> simp [List.getD_eq_getElem?_getD,h,hf]
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons,ih]
    simp only [step,run,List.map_append,List.map_cons,List.map_nil,hop,List.map_map,Function.comp_def,get]

end PEqualNP.Research.PlaneCase35R220TriangleCost.Core

open PEqualNP.Research.PlaneCase35R220TriangleCost.Core PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Research.PlaneCase35R220TriangleCost :
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
  let bits := fun (x : Nat) => (List.range 45).map (fun i => x.testBit i)
  let sig := fun (i : Nat) => ((C.wires (bits 0x44002001)).getD i false,
      (C.wires (bits 0x200010)).getD i false, (C.wires (bits 0x68000020080)).getD i false)
  (∀ t ∈ ([(true,true,false),(true,false,true),(false,true,true)] : List (Bool × Bool × Bool)),
    ∃ i, sig i = t) →
  3 ≤ (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec
    (motive := fun _ => Bool) false true false (fun _ => false) false g.op)).length := by
  intro C mono bits sig available
  let ws : List Sig := (List.range 45).map fun i =>
    ((0x44002001 : Nat).testBit i,(0x200010 : Nat).testBit i,(0x68000020080 : Nat).testBit i)
  let final := C.gates.foldl step ws
  have proj (f : Sig → Bool) (hf : f bot = false) (hop : ∀ op xs, f (out op xs) = op.eval (xs.map f))
      (x : Nat) (init : ws.map f = bits x) (i : Nat) :
      (C.wires (bits x)).getD i false = f (final.getD i bot) := by
    have eqv := project f hf hop C.gates ws
    rw [init] at eqv
    change (C.gates.foldl run (bits x)).getD i false = _
    rw [← eqv]
    change (final.map f).getD i false = _
    by_cases h : i < final.length <;> simp [List.getD_eq_getElem?_getD,h,hf]
  have get (i : Nat) : sig i = final.getD i bot := by
    have a := proj Prod.fst rfl (fun _ _ => rfl) 0x44002001 (by simp [ws,bits,List.map_map,Function.comp_def]) i
    have b := proj (fun x => x.2.1) rfl (fun _ _ => rfl) 0x200010 (by simp [ws,bits,List.map_map,Function.comp_def]) i
    have c := proj (fun x => x.2.2) rfl (fun _ _ => rfl) 0x68000020080 (by simp [ws,bits,List.map_map,Function.comp_def]) i
    exact Prod.ext a (Prod.ext b c)
  have incl : targets ⊆ seen final := by
    intro t ht
    obtain ⟨i,hi⟩ := available t (by simpa [targets] using ht)
    rw [get] at hi
    by_cases ix : i < final.length
    · apply Finset.mem_inter.mpr
      refine ⟨List.mem_toFinset.mpr ?_,ht⟩
      rw [← hi]
      simp [List.getD_eq_getElem?_getD,ix]
    · have e : t = bot := by simpa [List.getD_eq_getElem?_getD,ix] using hi.symm
      exact False.elim ((by decide : bot ∉ targets) (e ▸ ht))
  have bound := budget C.gates ws (fun g hg => ⟨by simpa using (mono g hg).1,(mono g hg).2⟩)
  have start : (seen ws).card = 0 := by decide
  have three : targets.card = 3 := by decide
  change 3 ≤ (C.gates.filter countOr).length
  change (seen final).card ≤ _ at bound
  have enough := Finset.card_le_card incl
  omega
