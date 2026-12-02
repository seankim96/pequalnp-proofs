import Mathlib.Tactic.ByContra

namespace PEqualNP.Research

private def covers {R : Type} (pos d t : R → Prop) : Prop :=
  ∀ r, (pos r → t r → d r) ∧ (¬ pos r → d r → t r)

private def safe {R : Type} (pos g t : R → Prop) : Prop :=
  ∀ r, pos r → t r → g r

private def flex {R I : Type} (pos g d : R → Prop) (t : I → R → Prop) : Prop :=
  ∀ i, covers pos d (t i) ∨ covers pos (fun r => d r ∧ g r) (t i)

private def uniform {R I : Type} (pos g d : R → Prop) (t : I → R → Prop) : Prop :=
  (∀ i, covers pos d (t i)) ∨ (∀ i, covers pos (fun r => d r ∧ g r) (t i))

private def gapRow {R I : Type} (pos g : R → Prop) (t : I → R → Prop) (r : R) : Prop :=
  ¬ pos r ∧ ¬ g r ∧ (∃ i, ¬ safe pos g (t i)) ∧
    (∃ i, ¬ t i r) ∧ ∀ i, ¬ safe pos g (t i) → t i r

private def sparse {R I : Type} (pos : R → Prop) (t : I → R → Prop) (bad r : R) : Prop :=
  (pos r ∧ ∃ i, t i r) ∨ r = bad

/-- A donor that covers each target with its own mask choice fails both uniform choices
exactly when it accepts a separating negative row. Every such row gives a donor whose only
accepted negative is that row. -/
theorem PlaneUniformGuardGapRow :
    ∀ (R I : Type) (pos g : R → Prop) (t : I → R → Prop),
    (∀ d, flex pos g d t → (¬ uniform pos g d t ↔ ∃ r, d r ∧ gapRow pos g t r)) ∧
    (∀ r, gapRow pos g t r → flex pos g (sparse pos t r) t ∧ ¬ uniform pos g (sparse pos t r) t) := by
  classical
  intro R I pos g t
  have maskedSafe (d : R → Prop) (i : I)
      (h : covers pos (fun r => d r ∧ g r) (t i)) : safe pos g (t i) :=
    fun r hp ht => ((h r).1 hp ht).2
  have obstruct (d : R → Prop) (r : R) (hd : d r) (gap : gapRow pos g t r) :
      ¬ uniform pos g d t := by
    obtain ⟨hn, _, ⟨u, hu⟩, ⟨v, hv⟩, _⟩ := gap
    rintro (raw | masked)
    · exact hv ((raw v r).2 hn hd)
    · exact hu (maskedSafe d u (masked u))
  constructor
  · intro d hf
    constructor
    · intro bad
      have posOK (i : I) (r : R) (hp : pos r) (ht : t i r) : d r := by
        rcases hf i with h | h
        · exact (h r).1 hp ht
        · exact ((h r).1 hp ht).1
      have clash : ∃ r, ¬ pos r ∧ d r ∧ ∃ i, ¬ t i r := by
        by_contra! clear
        apply bad
        exact Or.inl (fun i r => ⟨posOK i r, fun hn hd => clear r hn hd i⟩)
      obtain ⟨r, hn, hd, v, hv⟩ := clash
      have someUnsafe : ∃ i, ¬ safe pos g (t i) := by
        by_contra! hs
        apply bad
        right
        intro i s
        refine ⟨fun hp ht => ⟨posOK i s hp ht, hs i s hp ht⟩, ?_⟩
        intro neg h
        rcases hf i with raw | masked
        · exact (raw s).2 neg h.1
        · exact (masked s).2 neg h
      refine ⟨r, hd, hn, ?_, someUnsafe, ⟨v, hv⟩, ?_⟩
      · intro hg
        rcases hf v with raw | masked
        · exact hv ((raw r).2 hn hd)
        · exact hv ((masked r).2 hn ⟨hd, hg⟩)
      · intro i hu
        rcases hf i with raw | masked
        · exact (raw r).2 hn hd
        · exact (hu (maskedSafe d i masked)).elim
    · rintro ⟨r, hd, gap⟩
      exact obstruct d r hd gap
  · intro r gap
    refine ⟨?_, obstruct _ r (Or.inr rfl) gap⟩
    intro i
    by_cases hs : safe pos g (t i)
    · right
      intro s
      refine ⟨fun hp ht => ⟨Or.inl ⟨hp, i, ht⟩, hs s hp ht⟩, ?_⟩
      rintro neg ⟨h, hg⟩
      rcases h with ⟨hp, _⟩ | eq
      · exact (neg hp).elim
      · exact (gap.2.1 (eq ▸ hg)).elim
    · left
      intro s
      refine ⟨fun hp ht => Or.inl ⟨hp, i, ht⟩, ?_⟩
      intro neg h
      rcases h with ⟨hp, _⟩ | eq
      · exact (neg hp).elim
      · exact eq ▸ gap.2.2.2.2 i hs

end PEqualNP.Research
