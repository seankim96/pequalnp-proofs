import PEqualNP.Defs.MetaComplexityLgpMono

/-! The two remaining fourth-grant paths under (14,367) append OR(14,21)
and OR(4,13) in opposite orders. Swapping their two wire addresses gives
an exact translation of every suffix circuit, including its output read. -/
namespace PEqualNP.Research.PlaneCase35IndependentGrantSwap.Core
open PEqualNP.CircuitLowerBounds

private def swap (n i : Nat) := if i = n then n+1 else if i = n+1 then n else i

private def rename (n : Nat) (g : Gate) : Gate :=
  {g with inputs := g.inputs.map (swap n)}

private def step (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map (fun i => ws.getD i false))]

private theorem readSwap (base tail : List Bool) (a b : Bool) (i : Nat) :
    (base ++ [b,a] ++ tail).getD (swap base.length i) false =
    (base ++ [a,b] ++ tail).getD i false := by
  by_cases h : i < base.length
  · have hn : i ≠ base.length := by omega
    have hs : i ≠ base.length + 1 := by omega
    simp [swap, hn, hs, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_left, h]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    cases k with
    | zero => simp [swap, List.getD_eq_getElem?_getD, List.append_assoc]
    | succ k =>
      cases k with
      | zero => simp [swap, List.getD_eq_getElem?_getD, List.append_assoc]
      | succ k =>
        simp [swap,List.getD_eq_getElem?_getD,List.append_assoc,
          List.getElem?_append_right (by omega : base.length ≤ base.length + (k+2))]

private theorem suffix (base : List Bool) (a b : Bool) (gs : List Gate) (tail : List Bool) :
    ∃ ext : List Bool,
      gs.foldl step (base ++ [a,b] ++ tail) = base ++ [a,b] ++ ext ∧
      (gs.map (rename base.length)).foldl step (base ++ [b,a] ++ tail) =
        base ++ [b,a] ++ ext := by
  induction gs generalizing tail with
  | nil => exact ⟨tail,rfl,rfl⟩
  | cons g gs ih =>
    let ws := base ++ [a,b] ++ tail
    let w := g.op.eval (g.inputs.map fun i => ws.getD i false)
    have args : (g.inputs.map (swap base.length)).map
        (fun i => (base ++ [b,a] ++ tail).getD i false) =
        g.inputs.map (fun i => ws.getD i false) := by
      simp only [List.map_map,Function.comp_def,readSwap,ws]
    obtain ⟨ext,h₁,h₂⟩ := ih (tail ++ [w])
    refine ⟨ext,?_,?_⟩
    · simpa only [List.foldl_cons,step,w,ws,List.append_assoc] using h₁
    · simp only [List.map_cons,List.foldl_cons,step,rename,args]
      simpa only [w,ws,List.append_assoc] using h₂

end PEqualNP.Research.PlaneCase35IndependentGrantSwap.Core

open PEqualNP.Research.PlaneCase35IndependentGrantSwap.Core PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Research.PlaneCase35IndependentGrantSwap :
  ∀ (n : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
    let perm := fun i : Nat => if i = n then n+1 else if i = n+1 then n else i
    let D : PEqualNP.CircuitLowerBounds.Circuit :=
      ⟨C.gates.map (fun g => {g with inputs := g.inputs.map perm}), perm C.output⟩
    D.size = C.size ∧
    (PEqualNP.MetaComplexity.Monotone2 D ↔ PEqualNP.MetaComplexity.Monotone2 C) ∧
    ∀ (base : List Bool), base.length = n → ∀ (a b : Bool) (tail : List Bool),
      D.eval (base ++ [b,a] ++ tail) = C.eval (base ++ [a,b] ++ tail) := by
  intro n C perm D
  refine ⟨by simp [D,Circuit.size],?_,?_⟩
  · simp [D,PEqualNP.MetaComplexity.Monotone2]
  · intro base h a b tail
    subst n
    obtain ⟨ext,h₁,h₂⟩ := suffix base a b C.gates tail
    change ((C.gates.map (rename base.length)).foldl step _).getD
      (swap base.length C.output) false = (C.gates.foldl step _).getD C.output false
    rw [h₁,h₂]
    exact readSwap base ext a b C.output
