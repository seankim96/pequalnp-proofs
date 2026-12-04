import PEqualNP.Defs.MetaComplexityLgpMono

/-! Replace a search for k conjunctions by a colouring of the positive rows.
Each colour class needs, at each negative pivot, one available factor that
rejects that pivot and accepts the entire class. Empty classes are allowed. -/

theorem PEqualNP.Research.PlaneJointCoverColouring :
  ∀ (bank : List (Nat → Bool)) (pos neg : Nat → Prop) (k : Nat),
    (∃ terms : Fin k → List (Nat → Bool),
      (∀ i, ∀ w ∈ terms i, w ∈ bank) ∧
      (∀ i n, neg n → (terms i).all (fun w => w n) = false) ∧
      ∀ p, pos p → ∃ i, (terms i).all (fun w => w p) = true) ↔
    (∃ colour : {p : Nat // pos p} → Fin k,
      ∀ i n, neg n → ∃ w ∈ bank, w n = false ∧
        ∀ p : {p : Nat // pos p}, colour p = i → w p.val = true) := by
  classical
  intro bank pos neg k
  constructor
  · rintro ⟨terms, legal, reject, accept⟩
    let c := fun p : {p : Nat // pos p} => Classical.choose (accept p.val p.property)
    refine ⟨c, ?_⟩
    intro i n hn
    have fail := reject i n hn
    have ex : ∃ w ∈ terms i, w n = false := by
      by_contra! h
      have all : (terms i).all (fun w => w n) = true :=
        List.all_eq_true.mpr (fun w hw => by simpa using h w hw)
      simp [fail] at all
    obtain ⟨w,hw,hnw⟩ := ex
    refine ⟨w,legal i w hw,hnw,?_⟩
    intro p hp
    subst i
    exact List.all_eq_true.mp (Classical.choose_spec (accept p.val p.property)) w hw
  · rintro ⟨c, factors⟩
    let good := fun (i : Fin k) (w : Nat → Bool) =>
      ∀ p : {p : Nat // pos p}, c p = i → w p.val = true
    let terms := fun i => bank.filter (fun w => decide (good i w))
    refine ⟨terms, fun _ _ hw => (List.mem_filter.mp hw).1, ?_, ?_⟩
    · intro i n hn
      obtain ⟨w,hw,off,hgood⟩ := factors i n hn
      apply Bool.eq_false_iff.mpr
      intro yes
      have mem : w ∈ terms i := List.mem_filter.mpr ⟨hw, decide_eq_true hgood⟩
      have on := List.all_eq_true.mp yes w mem
      simp [off] at on
    · intro p hp
      let x : {p : Nat // pos p} := ⟨p,hp⟩
      refine ⟨c x,List.all_eq_true.mpr ?_⟩
      intro w hw
      have ok : good (c x) w := of_decide_eq_true (List.mem_filter.mp hw).2
      exact ok x rfl
