import Mathlib.Tactic.Tauto

/-- Exact simultaneous replacement of two wires observed by symmetric monotone receivers. -/
theorem PEqualNP.Research.PlaneUnorderedPreloadCover :
∀ (R : Type) (target : R → Prop)
    (sources donors : (R → Prop × Prop) → Prop),
    let le := fun (p q : Prop × Prop) =>
      ((p.1 ∧ p.2) → q.1 ∧ q.2) ∧ ((p.1 ∨ p.2) → q.1 ∨ q.2)
    (∀ x, sources x → ∃ y, donors y ∧ ∀ r,
      (target r → le (x r) (y r)) ∧ (¬target r → le (y r) (x r))) ↔
    (∀ f : R → Prop × Prop → Prop,
      (∀ r a b, (a.1 → b.1) → (a.2 → b.2) → f r a → f r b) →
      (∀ r a b, f r (a,b) ↔ f r (b,a)) →
      (∃ x, sources x ∧ ∀ r, f r (x r) ↔ target r) →
      ∃ y, donors y ∧ ∀ r, f r (y r) ↔ target r)
 := by
  classical
  intro R target sources donors le
  have refl (p : Prop × Prop) : le p p := ⟨id, id⟩
  have trans (p q s : Prop × Prop) (hp : le p q) (hq : le q s) : le p s :=
    ⟨fun h => hq.1 (hp.1 h), fun h => hq.2 (hp.2 h)⟩
  have lift (f : Prop × Prop → Prop)
      (mono : ∀ a b : Prop × Prop, (a.1 → b.1) → (a.2 → b.2) → f a → f b)
      (sym : ∀ a b, f (a,b) ↔ f (b,a)) (p q : Prop × Prop) (h : le p q) :
      f p → f q := by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    change ((a ∧ b → c ∧ d) ∧ (a ∨ b → c ∨ d)) at h
    have alt : ((a → c) ∧ (b → d)) ∨ ((a → d) ∧ (b → c)) := by tauto
    rcases alt with ⟨ac,bd⟩ | ⟨ad,bc⟩
    · exact mono _ _ ac bd
    · exact fun hp => (sym d c).mp (mono _ _ ad bc hp)
  constructor
  · rintro cover f mono sym ⟨x,hx,ok⟩
    obtain ⟨y,hy,h⟩ := cover x hx
    refine ⟨y,hy,fun r => ⟨?_,?_⟩⟩
    · intro fy
      apply Classical.byContradiction
      intro hn
      exact hn ((ok r).mp (lift (f r) (mono r) (sym r) _ _ ((h r).2 hn) fy))
    · intro hr
      exact lift (f r) (mono r) (sym r) _ _ ((h r).1 hr) ((ok r).mpr hr)
  · intro transfer x hx
    let f (r : R) (p : Prop × Prop) :=
      if target r then le (x r) p else ¬ le p (x r)
    have upward (r : R) (p q : Prop × Prop) (h : le p q) : f r p → f r q := by
      by_cases hr : target r
      · simpa only [f, ite_eq_left hr] using (fun h0 => trans _ _ _ h0 h)
      · simpa only [f, ite_eq_right hr] using (fun h0 h1 => h0 (trans _ _ _ h h1))
    have swap (a b : Prop) : le (a,b) (b,a) := ⟨And.symm, Or.symm⟩
    have mono (r : R) (a b : Prop × Prop) (h1 : a.1 → b.1) (h2 : a.2 → b.2) :=
      upward r a b ⟨fun h => ⟨h1 h.1, h2 h.2⟩, Or.imp h1 h2⟩
    have sym (r : R) (a b : Prop) : f r (a,b) ↔ f r (b,a) :=
      ⟨upward r _ _ (swap a b), upward r _ _ (swap b a)⟩
    have ok (r : R) : f r (x r) ↔ target r := by
      by_cases hr : target r <;> simp [f, hr, refl]
    obtain ⟨y,hy,hit⟩ := transfer f mono sym ⟨x,hx,ok⟩
    refine ⟨y,hy,fun r => ⟨?_,?_⟩⟩
    · intro hr
      simpa only [f, ite_eq_left hr] using (hit r).mpr hr
    · intro hn
      apply Classical.byContradiction
      intro h
      exact hn ((hit r).mp (by simpa only [f, ite_eq_right hn] using h))
