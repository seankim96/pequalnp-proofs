import PEqualNP.Defs.MetaComplexityLgpMono

/-! One clause may use arbitrarily many products sharing a guard. Splitting
it on the guard costs one clause regardless of the number of such products. -/

theorem PEqualNP.Research.PlaneSharedGuardClauseUses :
  ∀ {ι : Type} (guard : ι) (cs : List (List ι × List ι)),
    ∃ base : List (List ι),
      base.length = cs.length + cs.countP (fun c => !c.2.isEmpty) ∧
      ∀ row : ι → Bool, base.all (fun c => c.any row) =
        cs.all (fun c => c.1.any row || c.2.any (fun i => row guard && row i)) := by
  intro ι guard cs
  induction cs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons entry cs ih =>
    obtain ⟨tail, size, eval⟩ := ih
    rcases entry with ⟨old, guarded⟩
    cases guarded with
    | nil =>
      refine ⟨old :: tail, ?_, ?_⟩
      · simp [size, List.countP_cons] <;> omega
      · intro row
        simp [eval]
    | cons x xs =>
      refine ⟨(guard :: old) :: (old ++ (x :: xs)) :: tail, ?_, ?_⟩
      · simp [size, List.countP_cons] <;> omega
      · intro row
        cases h : row guard <;> cases k : old.any row <;>
          simp [h, k, eval, List.any_append]
