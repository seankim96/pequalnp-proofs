import Mathlib.Data.Nat.Basic

/-- A failed raw-or-masked replacement has a witness on one row or an opposed pair. -/
theorem PEqualNP.Research.PlaneGuardedTwoRowObstruction :
    ∀ (R : Type) (pos guard donor target : R → Prop),
    let covers := fun (d : R → Prop) => ∀ r,
      (pos r → target r → d r) ∧ (¬pos r → d r → target r)
    ¬ (covers donor ∨ covers (fun r => donor r ∧ guard r)) ↔
      (∃ r, pos r ∧ target r ∧ ¬donor r) ∨
      (∃ r, ¬pos r ∧ donor r ∧ guard r ∧ ¬target r) ∨
      ((∃ p, pos p ∧ target p ∧ donor p ∧ ¬guard p) ∧
       (∃ n, ¬pos n ∧ donor n ∧ ¬guard n ∧ ¬target n)) := by
  classical
  intro R pos guard donor target covers
  constructor
  · intro fail
    by_cases lost : ∃ r, pos r ∧ target r ∧ ¬donor r
    · exact Or.inl lost
    by_cases leak : ∃ r, ¬pos r ∧ donor r ∧ guard r ∧ ¬target r
    · exact Or.inr (Or.inl leak)
    have keep (r) (hp : pos r) (ht : target r) : donor r := by
      by_contra hd
      exact lost ⟨r, hp, ht, hd⟩
    right
    right
    constructor
    · by_contra h
      apply fail
      right
      intro r
      constructor
      · intro hp ht
        refine ⟨keep r hp ht, ?_⟩
        by_contra hg
        exact h ⟨r, hp, ht, keep r hp ht, hg⟩
      · rintro hn ⟨hd, hg⟩
        by_contra ht
        exact leak ⟨r, hn, hd, hg, ht⟩
    · by_contra h
      apply fail
      left
      intro r
      refine ⟨keep r, ?_⟩
      intro hn hd
      by_contra ht
      by_cases hg : guard r
      · exact leak ⟨r, hn, hd, hg, ht⟩
      · exact h ⟨r, hn, hd, hg, ht⟩
  · intro bad choice
    rcases bad with ⟨r, hp, ht, hd⟩ | ⟨r, hn, hd, hg, ht⟩ | ⟨⟨p, hp, tp, _, gp⟩, ⟨n, hn, dn, _, tn⟩⟩
    · rcases choice with raw | masked
      · exact hd ((raw r).1 hp ht)
      · exact hd ((masked r).1 hp ht).1
    · rcases choice with raw | masked
      · exact ht ((raw r).2 hn hd)
      · exact ht ((masked r).2 hn ⟨hd, hg⟩)
    · rcases choice with raw | masked
      · exact tn ((raw n).2 hn dn)
      · exact gp ((masked p).1 hp tp).2
