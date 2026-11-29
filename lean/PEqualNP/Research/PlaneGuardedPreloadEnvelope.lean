import Mathlib.Data.Nat.Basic

/-- A donor covers this signed envelope exactly when it supplies every target,
with the choice of masking by the guard made once per target. -/
theorem PEqualNP.Research.PlaneGuardedPreloadEnvelope :
    ∀ (R I : Type) (positive guard donor : R → Prop) (target : I → R → Prop),
    let covers := fun (d q : R → Prop) => ∀ r,
      (positive r → q r → d r) ∧ (¬ positive r → d r → q r)
    let maskable := fun i => ∀ r, positive r → target i r → guard r
    let envelope := fun r =>
      (positive r ∧ ∃ i, target i r) ∨
      (¬ positive r ∧ ∀ i, target i r ∨ (maskable i ∧ ¬ guard r))
    covers donor envelope ↔
      ∀ i, covers donor (target i) ∨ covers (fun r => donor r ∧ guard r) (target i) := by
  classical
  intro R I positive guard donor target covers maskable envelope
  constructor
  · intro joined i
    have pos (r : R) (hr : positive r) (hq : target i r) : donor r :=
      (joined r).1 hr (Or.inl ⟨hr, i, hq⟩)
    have neg (r : R) (hr : ¬ positive r) (hd : donor r) :
        target i r ∨ (maskable i ∧ ¬ guard r) := by
      rcases (joined r).2 hr hd with hit | clear
      · exact (hr hit.1).elim
      · exact clear.2 i
    by_cases hm : maskable i
    · right
      intro r
      constructor
      · exact fun hr hq => ⟨pos r hr hq, hm r hr hq⟩
      · intro hr h
        exact (neg r hr h.1).resolve_right (fun bad => bad.2 h.2)
    · left
      exact fun r => ⟨pos r, fun hr hd => (neg r hr hd).resolve_right (fun bad => hm bad.1)⟩
  · intro each r
    constructor
    · intro hr he
      rcases he with ⟨_, i, hq⟩ | ⟨hn, _⟩
      · rcases each i with raw | masked
        · exact (raw r).1 hr hq
        · exact ((masked r).1 hr hq).1
      · exact (hn hr).elim
    · intro hr hd
      refine Or.inr ⟨hr, fun i => ?_⟩
      rcases each i with raw | masked
      · exact Or.inl ((raw r).2 hr hd)
      · by_cases hg : guard r
        · exact Or.inl ((masked r).2 hr ⟨hd, hg⟩)
        · exact Or.inr ⟨fun s hs hq => ((masked s).1 hs hq).2, hg⟩
