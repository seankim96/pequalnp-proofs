import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Data.Finset.Card

/-! Granting one union can save one wire in a cover exactly when an old
cover within the extra unit of budget can use both operands. Apply to the
wires false at a fixed negative row whenever the grant is also false there. -/
theorem PEqualNP.Research.PlaneOrGrantCoverExchange :
  ∀ {ι : Type} [DecidableEq ι] (bank : Finset (Finset ι)) (a b target : Finset ι)
    (k : ℕ), a ∈ bank → b ∈ bank → a ≠ b →
    let hits := fun (c : Finset (Finset ι)) => ∀ x ∈ target, ∃ s ∈ c, x ∈ s
    (∃ c ⊆ insert (a ∪ b) bank, c.card ≤ k ∧ hits c) ↔
      (∃ c ⊆ bank, c.card ≤ k ∧ hits c) ∨
      (∃ c ⊆ bank, a ∈ c ∧ b ∈ c ∧ c.card ≤ k + 1 ∧ hits c) := by
  intro ι _ bank a b target k ha hb hab hits
  constructor
  · rintro ⟨c, sub, budget, cover⟩
    by_cases hg : a ∪ b ∈ c
    · right
      let d := c.erase (a ∪ b)
      have ds : d ⊆ bank := by
        intro s hs
        rcases Finset.mem_insert.mp (sub (Finset.mem_erase.mp hs).2) with eq | h
        · exact False.elim ((Finset.mem_erase.mp hs).1 eq)
        · exact h
      refine ⟨insert a (insert b d), Finset.insert_subset ha (Finset.insert_subset hb ds),
        by simp, by simp, ?_, ?_⟩
      · have e := Finset.card_erase_add_one hg
        have p := Finset.card_insert_le a (insert b d)
        have q := Finset.card_insert_le b d
        change d.card + 1 = c.card at e
        omega
      · intro x hx
        obtain ⟨s, hs, hxs⟩ := cover x hx
        by_cases eq : s = a ∪ b
        · rw [eq] at hxs
          rcases Finset.mem_union.mp hxs with h | h
          · exact ⟨a, by simp, h⟩
          · exact ⟨b, by simp, h⟩
        · exact ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨eq, hs⟩)), hxs⟩
    · left
      refine ⟨c, ?_, budget, cover⟩
      intro s hs
      exact (Finset.mem_insert.mp (sub hs)).resolve_left (fun eq => hg (eq ▸ hs))
  · rintro (⟨c, sub, budget, cover⟩ | ⟨c, sub, ac, bc, budget, cover⟩)
    · exact ⟨c, sub.trans (Finset.subset_insert _ _), budget, cover⟩
    · let d := (c.erase a).erase b
      have bd : b ∈ c.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, bc⟩
      refine ⟨insert (a ∪ b) d, ?_, ?_, ?_⟩
      · apply Finset.insert_subset_insert
        exact (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans sub)
      · have p := Finset.card_erase_add_one ac
        have q := Finset.card_erase_add_one bd
        change d.card + 1 = (c.erase a).card at q
        have h := Finset.card_insert_le (a ∪ b) d
        omega
      · intro x hx
        obtain ⟨s, hs, hxs⟩ := cover x hx
        by_cases sa : s = a
        · exact ⟨a ∪ b, by simp, Finset.mem_union_left _ (sa ▸ hxs)⟩
        by_cases sb : s = b
        · exact ⟨a ∪ b, by simp, Finset.mem_union_right _ (sb ▸ hxs)⟩
        exact ⟨s, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨sb, Finset.mem_erase.mpr ⟨sa, hs⟩⟩), hxs⟩
