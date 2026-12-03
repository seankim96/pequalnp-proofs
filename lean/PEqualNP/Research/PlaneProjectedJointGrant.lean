import Mathlib.Data.List.Basic
namespace PEqualNP.Research.PlaneProjectedJointGrant.Core
abbrev Col := Sum (Fin 52) (Fin 468) → Prop
def covers (t w : Col) := ∀ p, t (.inl p) → w (.inl p)
def meet (bank : List Col) (pick : Col → Prop) (g : Col) : Col :=
  fun r => g r ∧ ∀ w ∈ bank, pick w → w r
def orderOn (rows : List (Fin 468)) (a b : Col) :=
  covers a b ∧ ∀ j ∈ rows, b (.inr j) → a (.inr j)
def leastGrant (bank targets : List Col) : Col := Sum.elim
  (fun p => ∃ t ∈ targets, t (.inl p))
  (fun j => ∀ t ∈ targets, (∀ w ∈ bank, covers t w → w (.inr j)) → t (.inr j))
end PEqualNP.Research.PlaneProjectedJointGrant.Core
open PEqualNP.Research.PlaneProjectedJointGrant.Core in
theorem PEqualNP.Research.PlaneProjectedJointGrant : ∀ (bank targets : List Col) (rows : List (Fin 468)) (g : Col),
    (∀ t ∈ targets, ∃ pick : Col → Prop, orderOn rows t (meet bank pick g)) ↔
      orderOn rows (leastGrant bank targets) g := by
  intro bank targets rows g
  constructor
  · intro feasible
    constructor
    · intro p hp
      obtain ⟨t, ht, hit⟩ := hp
      obtain ⟨pick, good, _⟩ := feasible t ht
      exact (good p hit).1
    · intro j hj gj t ht carrier
      obtain ⟨pick, pos, neg⟩ := feasible t ht
      apply neg j hj
      refine ⟨gj, ?_⟩
      intro w hw selected
      exact carrier w hw (fun p hp => (pos p hp).2 w hw selected)
  · rintro ⟨pos, neg⟩ t ht
    refine ⟨covers t, ?_, ?_⟩
    · intro p hp
      exact ⟨pos p ⟨t, ht, hp⟩, fun w _ hw => hw p hp⟩
    · intro j hj masked
      exact neg j hj masked.1 t ht masked.2
