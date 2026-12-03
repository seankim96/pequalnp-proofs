import PEqualNP.Defs.MetaComplexityLgpMono

/-! Move a precomputed second input in front of an independent binary OR.
The continuation is relabelled at the two adjacent input indices. Later
gate indices and default-false invalid reads keep their meanings. -/
namespace PEqualNP.Research.PlaneCommutePreloadedOr.Core
open PEqualNP.CircuitLowerBounds

private def swap : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, i+2 => i+2
  | _+1, 0 => 0
  | n+1, i+1 => swap n i + 1

private theorem readSwap (xs : List Bool) (a b : Bool) (tail : List Bool) (i : Nat) :
    (xs ++ a :: b :: tail).getD i false =
      (xs ++ b :: a :: tail).getD (swap xs.length i) false := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private def changeGate (n : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (swap n)⟩

private def advance (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem run (gs : List Gate) (xs : List Bool) (a b : Bool) (tail : List Bool) :
    ∃ us, gs.foldl advance (xs ++ a :: b :: tail) = xs ++ a :: b :: us ∧
      (gs.map (changeGate xs.length)).foldl advance (xs ++ b :: a :: tail) = xs ++ b :: a :: us := by
  induction gs generalizing tail with
  | nil => exact ⟨tail,rfl,rfl⟩
  | cons g gs ih =>
    let args := g.inputs.map (fun i => (xs ++ a :: b :: tail).getD i false)
    let next := tail ++ [g.op.eval args]
    have argsEq : (g.inputs.map (swap xs.length)).map
        (fun i => (xs ++ b :: a :: tail).getD i false) = args := by
      simp only [args,List.map_map,Function.comp_def]
      exact List.map_congr_left (fun i _ => (readSwap xs a b tail i).symm)
    have left : advance (xs ++ a :: b :: tail) g = xs ++ a :: b :: next := by
      simp only [advance,next,args,List.append_assoc,List.cons_append]
    have right : advance (xs ++ b :: a :: tail) (changeGate xs.length g) =
        xs ++ b :: a :: next := by
      simp only [advance,changeGate,argsEq,next,List.append_assoc,List.cons_append]
    obtain ⟨us,l,r⟩ := ih next
    exact ⟨us,by simpa only [List.foldl_cons,left] using l,
      by simpa only [List.map_cons,List.foldl_cons,right] using r⟩

private noncomputable def isOr (g : Gate) : Bool :=
  GateOp.rec (motive := fun _ => Bool) false true false (fun _ => false) false g.op

private theorem keepOr (n : Nat) (gs : List Gate) :
    ((gs.map (changeGate n)).filter isOr).length = (gs.filter isOr).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h : isOr (changeGate n g) = isOr g := rfl
    cases v : isOr g <;> simp [h,v,ih]

private def transform (C : Circuit) (n i j : Nat) : Circuit :=
  ⟨⟨.or,[i,j]⟩ :: C.gates.map (changeGate n), swap n C.output⟩

end PEqualNP.Research.PlaneCommutePreloadedOr.Core
open PEqualNP.CircuitLowerBounds PEqualNP.Research.PlaneCommutePreloadedOr.Core in
theorem PEqualNP.Research.PlaneCommutePreloadedOr :
  ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (n i j : Nat),
  PEqualNP.MetaComplexity.Monotone2 C → i < n → j < n →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 D ∧ D.size = C.size + 1 ∧
    (D.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool)
      false true false (fun _ => false) false g.op)).length =
    (C.gates.filter (fun g => PEqualNP.CircuitLowerBounds.GateOp.rec (motive := fun _ => Bool)
      false true false (fun _ => false) false g.op)).length + 1 ∧
    ∀ (xs : List Bool) (d : Bool), xs.length = n →
      D.eval (xs ++ [d]) = C.eval (xs ++ [xs.getD i false || xs.getD j false, d]) := by
  intro C n i j mono hi hj
  refine ⟨transform C n i j,?_,?_,?_,?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hg
      simpa [changeGate] using mono old hold
  · simp [transform,Circuit.size]
  · change ((⟨.or,[i,j]⟩ :: C.gates.map (changeGate n)).filter isOr).length =
        (C.gates.filter isOr).length + 1
    simp [show isOr ⟨.or,[i,j]⟩ = true by rfl,keepOr]
  · intro xs d hx
    subst n
    let a := xs.getD i false || xs.getD j false
    have read (k : Nat) (hk : k < xs.length) : (xs ++ [d]).getD k false = xs.getD k false := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_append,hk]
    have init : advance (xs ++ [d]) ⟨.or,[i,j]⟩ = xs ++ [d,a] := by
      simp only [advance,List.map_cons,List.map_nil,read i hi,read j hj,GateOp.eval,
        List.any_cons,List.any_nil,id_eq,Bool.or_false,a,List.append_assoc,List.cons_append,List.nil_append]
    obtain ⟨us,source,dest⟩ := run C.gates xs a d []
    change ((C.gates.map (changeGate xs.length)).foldl advance (advance (xs ++ [d]) ⟨.or,[i,j]⟩)).getD
      (swap xs.length C.output) false = (C.gates.foldl advance (xs ++ [a,d])).getD C.output false
    rw [init,dest,source]
    exact (readSwap xs a d us C.output).symm
