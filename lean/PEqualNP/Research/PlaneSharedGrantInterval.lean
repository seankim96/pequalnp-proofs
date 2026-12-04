import PEqualNP.Defs.MetaComplexityLgpMono

/-- The same added wire must realize every target by a nonempty conjunction.
Its forced positive and negative values form an exact feasibility test. -/
theorem PEqualNP.Research.PlaneSharedGrantInterval :
  ∀ (pos neg : List Nat) (bank targets : List (Nat → Bool)) (grant : Nat → Bool),
  let legal := fun (target w : Nat → Bool) => pos.all (fun p => !target p || w p)
  let eligible := fun target => bank.filter (legal target)
  let covers := fun (fs : List (Nat → Bool)) (target : Nat → Bool) =>
    fs ≠ [] ∧ (∀ p ∈ pos, target p = true → fs.all (fun w => w p) = true) ∧
    (∀ n ∈ neg, target n = false → fs.all (fun w => w n) = false)
  let needs := fun target => ¬ covers (eligible target) target
  (∀ target ∈ targets, ∃ fs : List (Nat → Bool),
      (∀ w ∈ fs, w ∈ grant :: bank) ∧ covers fs target) ↔
    (∀ p ∈ pos, (∃ t ∈ targets, needs t ∧ t p = true) → grant p = true) ∧
    (∀ n ∈ neg, (∃ t ∈ targets, needs t ∧ t n = false ∧
      (eligible t).all (fun w => w n) = true) → grant n = false) := by
  intro pos neg bank targets grant legal eligible covers needs
  have legal_iff (t w : Nat → Bool) : legal t w = true ↔
      ∀ p ∈ pos, t p = true → w p = true := by
    simp [legal, List.all_eq_true, Bool.or_eq_true]
    constructor
    · intro h p hp ht
      simpa [ht] using h p hp
    · intro h p hp
      cases e : t p <;> simp [e,h p hp]
  have eligPos (t : Nat → Bool) (p : Nat) (hp : p ∈ pos) (ht : t p = true) :
      (eligible t).all (fun w => w p) = true := by
    apply List.all_eq_true.mpr
    intro w hw
    exact (legal_iff t w).mp (List.mem_filter.mp hw).2 p hp ht
  constructor
  · intro h
    have mandatory (t : Nat → Bool) (ht : t ∈ targets) (need : needs t) :
        ∃ fs : List (Nat → Bool), grant ∈ fs ∧ covers fs t ∧
          ∀ w ∈ fs, w = grant ∨ w ∈ eligible t := by
      obtain ⟨fs,inside,nonempty,positive,negative⟩ := h t ht
      have allowed (w : Nat → Bool) (hw : w ∈ fs) : w = grant ∨ w ∈ eligible t := by
        rcases List.mem_cons.mp (inside w hw) with hg|hb
        · exact Or.inl hg
        · exact Or.inr (List.mem_filter.mpr ⟨hb,(legal_iff t w).mpr (fun p hp ht =>
            List.all_eq_true.mp (positive p hp ht) w hw)⟩)
      refine ⟨fs,?_,⟨nonempty,positive,negative⟩,allowed⟩
      by_contra missing
      have sub (w : Nat → Bool) (hw : w ∈ fs) := (allowed w hw).resolve_left (by
        intro eq
        exact missing (eq ▸ hw))
      apply need
      refine ⟨?_,eligPos t,?_⟩
      · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
        intro eq
        simpa [eq] using sub w hw
      · intro n hn ht
        cases e : (eligible t).all (fun w => w n) with
        | false => rfl
        | true =>
          have bad := List.all_eq_true.mpr (fun w hw => List.all_eq_true.mp e w (sub w hw))
          rw [negative n hn ht] at bad
          contradiction
    constructor
    · rintro p hp ⟨t,ht,need,hit⟩
      obtain ⟨fs,mem,cov,_⟩ := mandatory t ht need
      exact List.all_eq_true.mp (cov.2.1 p hp hit) grant mem
    · rintro n hn ⟨t,ht,need,miss,all⟩
      obtain ⟨fs,mem,cov,allowed⟩ := mandatory t ht need
      cases e : grant n with
      | false => rfl
      | true =>
        have bad : fs.all (fun w => w n) = true := List.all_eq_true.mpr (by
          intro w hw
          rcases allowed w hw with rfl|h
          · exact e
          · exact List.all_eq_true.mp all w h)
        rw [cov.2.2 n hn miss] at bad
        contradiction
  · rintro ⟨on,off⟩ t ht
    have sub (w : Nat → Bool) (hw : w ∈ eligible t) : w ∈ grant :: bank :=
      List.mem_cons_of_mem _ (List.mem_filter.mp hw).1
    by_cases need : needs t
    · refine ⟨grant :: eligible t,?_,List.cons_ne_nil _ _,?_,?_⟩
      · intro w hw
        exact (List.mem_cons.mp hw).elim (fun h => h ▸ List.mem_cons_self) (sub w)
      · intro p hp hit
        simp [on p hp ⟨t,ht,need,hit⟩,eligPos t p hp hit]
      · intro n hn miss
        cases e : (eligible t).all (fun w => w n) with
        | false => simp [e]
        | true => simp [e,off n hn ⟨t,ht,need,miss,e⟩]
    · exact ⟨eligible t,sub,Classical.not_not.mp need⟩
