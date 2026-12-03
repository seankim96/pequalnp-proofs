import Mathlib.Data.List.GetD
namespace PEqualNP.Research.PlaneFreeAndNormalForm.Core
abbrev Gate := Bool × Nat × Nat
abbrev Term := List Nat
abbrev Paid := Term × Term
def push {α : Type} (v : α) (s : Nat → α) : Nat → α := Nat.rec v (fun i _ => s i)
def cost (gs : List Gate) := gs.countP (fun g => !g.1)
def step (s : Nat → Bool) (g : Gate) :=
  push (if g.1 then s g.2.1 && s g.2.2 else s g.2.1 || s g.2.2) s
def paidStep (s : Nat → Bool) (h : Paid) :=
  push (h.1.all s || h.2.all s) s
def legal (n : Nat) (gs : List Gate) := ∀ i : Fin gs.length,
  (gs[i]).2.1 < n+i.val ∧ (gs[i]).2.2 < n+i.val
def validTerm (n : Nat) (q : Term) := q ≠ [] ∧ ∀ j ∈ q, j < n
def validPaid (n : Nat) (ps : List Paid) := ∀ i : Fin ps.length,
  validTerm (n+i.val) (ps[i]).1 ∧ validTerm (n+i.val) (ps[i]).2
private theorem compile (gs : List Gate) (n m : Nat) (names : Nat → Term)
    (ok : ∀ i < n, validTerm m (names i)) (lg : legal n gs) :
    ∃ (ps : List Paid) (out : Nat → Term), ps.length = cost gs ∧ validPaid m ps ∧
      (∀ i < n+gs.length, validTerm (m+ps.length) (out i)) ∧
      ∀ (x : Nat → Bool) (i : Nat),
        (gs.foldl step (fun j => (names j).all x)) i = (out i).all (ps.foldl paidStep x) := by
  induction gs generalizing n m names with
  | nil => exact ⟨[],names,rfl,fun i => Fin.elim0 i,by simpa using ok,fun _ _ => rfl⟩
  | cons g gs ih =>
    have head := lg ⟨0, by simp⟩
    have a := ok g.2.1 (by simpa using head.1)
    have b := ok g.2.2 (by simpa using head.2)
    have tail : legal (n+1) gs := by
      intro i
      have h := lg ⟨i.val+1, by simpa using i.isLt⟩
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    cases hh : g.1 with
    | true =>
      let names' := push (names g.2.1 ++ names g.2.2) names
      have ok' : ∀ i < n+1, validTerm m (names' i) := by
        intro i hi
        cases i with
        | zero =>
          change validTerm m (names g.2.1 ++ names g.2.2)
          exact ⟨by simp [a.1], fun j h => (List.mem_append.mp h).elim (a.2 j) (b.2 j)⟩
        | succ i => exact ok i (by omega)
      obtain ⟨ps,out,len,vp,vo,sem⟩ := ih (n+1) m names' ok' tail
      refine ⟨ps,out,by simpa [cost,hh] using len,vp,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using vo,?_⟩
      intro x i
      have eq : step (fun j => (names j).all x) g = fun j => (names' j).all x := by
        funext j
        cases j with
        | zero =>
          change (if g.1 then _ else _) = List.all (_ ++ _) x
          simp [hh,List.all_append]
        | succ j => rfl
      simpa only [List.foldl_cons,eq] using sem x i
    | false =>
      let h : Paid := (names g.2.1,names g.2.2)
      let names' := push [0] (fun j => (names j).map Nat.succ)
      have ok' : ∀ i < n+1, validTerm (m+1) (names' i) := by
        intro i hi
        cases i with
        | zero => change validTerm (m+1) [0]; simp [validTerm]
        | succ i =>
          have u := ok i (by omega)
          refine ⟨by simpa [names',push] using u.1, ?_⟩
          intro j hj
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
          exact Nat.succ_lt_succ (u.2 _ hk)
      obtain ⟨ps,out,len,vp,vo,sem⟩ := ih (n+1) (m+1) names' ok' tail
      refine ⟨h::ps,out,by simp [cost,hh] at len ⊢; omega,?_,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using vo,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨a,b⟩
        · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using vp j
      · intro x i
        have eq : step (fun j => (names j).all x) g = fun j => (names' j).all (paidStep x h) := by
          funext j
          cases j with
          | zero =>
            change (if g.1 then _ else _) = [0].all (paidStep x h)
            simp [hh,paidStep,h,push] <;> rfl
          | succ j =>
            change (names j).all x = ((names j).map Nat.succ).all (paidStep x h)
            rw [List.all_map]
            rfl
        simpa only [List.foldl_cons,eq] using sem (paidStep x h) i

end PEqualNP.Research.PlaneFreeAndNormalForm.Core
open PEqualNP.Research.PlaneFreeAndNormalForm.Core in
theorem PEqualNP.Research.PlaneFreeAndNormalForm : ∀ (n : Nat) (gs : List Gate), legal n gs →
    ∃ (ps : List Paid) (output : Nat → Term), ps.length = cost gs ∧ validPaid n ps ∧
      (∀ i < n+gs.length, validTerm (n+ps.length) (output i)) ∧
      ∀ (x : Nat → Bool) (i : Nat),
        (gs.foldl step x) i = (output i).all (ps.foldl paidStep x) := by
  intro n gs lg
  obtain ⟨ps,out,len,vp,vo,sem⟩ := compile gs n n (fun i => [i]) (by simp [validTerm]) lg
  exact ⟨ps,out,len,vp,vo,by simpa using sem⟩
