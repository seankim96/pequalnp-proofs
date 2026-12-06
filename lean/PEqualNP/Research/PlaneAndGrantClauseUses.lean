import PEqualNP.Defs.MetaComplexityLgpMono

/-! The Boolean tag marks clauses reading an extra AND wire. Removing that
wire costs at most one additional clause per use, independent of clause width. -/

theorem PEqualNP.Research.PlaneAndGrantClauseUses :
  ∀ {ι : Type} (a b : ι) (cs : List (Bool × List ι)),
    ∃ base : List (List ι), base.length = cs.length + cs.countP Prod.fst ∧
      ∀ row : ι → Bool, base.all (fun c => c.any row) =
        cs.all (fun c => c.2.any row || (c.1 && (row a && row b))) := by
  intro ι a b cs
  induction cs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons entry cs ih =>
    obtain ⟨tail, hlen, heval⟩ := ih
    rcases entry with ⟨tag, c⟩
    cases tag with
    | false =>
      refine ⟨c :: tail, ?_, ?_⟩
      · simp [hlen, List.countP_cons] <;> omega
      · intro row
        simp [heval]
    | true =>
      refine ⟨(a :: c) :: (b :: c) :: tail, ?_, ?_⟩
      · simp [hlen, List.countP_cons] <;> omega
      · intro row
        simp only [List.all_cons, List.any_cons, heval, Bool.true_and]
        cases c.any row <;> cases row a <;> cases row b <;> simp
